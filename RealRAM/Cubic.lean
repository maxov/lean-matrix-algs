import RealRAM.Inverse
import RealRAM.Layouts

namespace RealRAM.Dense
open Matrix Filter
noncomputable section

structure Square where
  n : ℕ
  A : Mat n n

def squareRep (a : Bank) : Rep Square := fun d s =>
  s.nat 0 0 = d.n ∧ s.nat 0 1 = d.n ∧ Holds a (flat d.A) s

theorem square_unique (a : Bank) : Unambiguous (squareRep a) := by
  rintro ⟨n, A⟩ ⟨m, B⟩ s ⟨hn, _, ha⟩ ⟨hm, _, hb⟩
  have e : n = m := hn.symm.trans hm
  cases e
  have eq : A = B := Matrix.ext fun i j => (cell ha i j).symm.trans (cell hb i j)
  cases eq
  rfl

/-- The proof of nonsingularity is a precondition. It has no machine cells. -/
structure Regular extends Square where
  inv : IsUnit A.det

theorem inverse_time : ComputableInTime (fun d : Regular => squareRep 1 d.toSquare)
    (squareRep 2) (fun d => ⟨d.n, d.A⁻¹⟩) (fun d => invTime d.n) := by
  refine computable_iff.mpr ⟨?_, square_unique 2, inverse, ?_⟩
  · exact fun d => ⟨⟨fun _ _ => d.n, fun _ => pad (flat d.A)⟩, rfl, rfl, pad_val _⟩
  intro d
  apply liftTriple
  rintro s ⟨hm, hn, ha⟩
  let b : Vec d.n := fun i => s.real 5 i
  apply (inverse_spec d.inv b).weaken _ _ le_rfl
  · rintro t ht
    subst t
    exact ⟨hm, hn, ha, fun _ => rfl⟩
  exact fun _ h => ⟨h.1.rows, h.1.cols, h.2⟩

structure RHS extends Regular where
  b : Vec n

theorem solve_time : ComputableInTime (fun d : RHS => Input d.A d.b)
    (vectorRep 6) (fun d => ⟨d.n, d.A⁻¹ *ᵥ d.b⟩) (fun d => solveTime d.n) := by
  refine computable_iff.mpr ⟨?_, vector_unique 6, solve, fun d => solve_eq d.inv d.b⟩
  intro d
  refine ⟨⟨fun _ _ => d.n, fun a => if a = 1 then pad (flat d.A) else pad d.b⟩,
    rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> simp

theorem inverse_cubic (L : Filter Regular) (pos : ∀ᶠ d in L, 1 ≤ d.n) :
    ComputableInO (fun d : Regular => squareRep 1 d.toSquare)
      (squareRep 2) (fun d => ⟨d.n, d.A⁻¹⟩) L (fun d => d.n^3) := by
  refine ⟨_, inverse_time, Asymptotics.IsBigO.of_bound 164 ?_⟩
  filter_upwards [pos] with d hd
  simp only [Real.norm_natCast]
  exact_mod_cast (cubic_bound d.n hd).1

theorem solve_cubic (L : Filter RHS) (pos : ∀ᶠ d in L, 1 ≤ d.n) :
    ComputableInO (fun d : RHS => Input d.A d.b)
      (vectorRep 6) (fun d => ⟨d.n, d.A⁻¹ *ᵥ d.b⟩) L (fun d => d.n^3) := by
  refine ⟨_, solve_time, Asymptotics.IsBigO.of_bound 164 ?_⟩
  filter_upwards [pos] with d hd
  simp only [Real.norm_natCast]
  exact_mod_cast (cubic_bound d.n hd).2

end
end RealRAM.Dense
