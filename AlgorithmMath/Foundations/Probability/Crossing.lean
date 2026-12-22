module
public import AlgorithmMath.Foundations.Probability.Weighted

/-! The first cumulative sum reaching the right edge of the random
cell gives a candidate. Check its left endpoint before accepting. -/
@[expose] public section
namespace RAMLib.Random
noncomputable section
variable {d R : ℕ} (v : Fin d → ℝ) (nn : ∀ i, 0 ≤ v i) (pos : 0 < ∑ i, v i) (z : Fin R)

def lower := point z * ∑ i, v i
def upper := edge z * ∑ i, v i

include pos in
theorem crossing :
    ∃ i : Fin d, upper v z ≤ cumulative v (i.val+1) ∧
      ∀ j ≤ i.val, cumulative v j < upper v z := by
  have ex : ∃ j, upper v z ≤ cumulative v j :=
    ⟨d,by simpa [cumulative,upper] using mul_le_of_le_one_left pos.le (edge_le z)⟩
  let j := Nat.find ex
  have high : upper v z ≤ cumulative v j := Nat.find_spec ex
  have le : j ≤ d := Nat.find_min' ex (by
    simpa [cumulative,upper] using mul_le_of_le_one_left pos.le (edge_le z))
  have hp : 0 < upper v z :=
    mul_pos (lt_of_le_of_lt (unit z).1 (point_lt z)) pos
  have nz : j ≠ 0 := fun e => hp.not_ge (by simpa [e,cumulative] using high)
  refine ⟨⟨j-1,by omega⟩,?_,?_⟩
  · simpa [show j-1+1 = j by omega] using high
  intro k hk
  change k ≤ j-1 at hk
  exact lt_of_not_ge (Nat.find_min ex (show k < j by omega))

theorem at_crossing (i : Fin d) (hi : upper v z ≤ cumulative v (i.val+1))
    (lo : cumulative v i.val < upper v z) :
    (weighted v nn pos).certify z = if lower v z < cumulative v i.val then none else some i := by
  split
  · next fail =>
    cases e : (weighted v nn pos).certify z with
    | none => rfl
    | some j =>
      have h := ((weighted v nn pos).certified z j).mp e
      have a : cumulative v j.val ≤ lower v z := (div_le_iff₀ pos).mp h.1
      have b : upper v z ≤ cumulative v (j.val+1) := (le_div_iff₀ pos).mp h.2
      rcases lt_or_ge j.val i.val with lt|ge
      · exact (lo.not_ge (b.trans (cumulative_mono nn lt))).elim
      exact (fail.not_ge ((cumulative_mono nn ge).trans a)).elim
  · next pass =>
    exact ((weighted v nn pos).certified z i).mpr
      ⟨(div_le_iff₀ pos).mpr (le_of_not_gt pass),(le_div_iff₀ pos).mpr hi⟩

end
end RAMLib.Random
