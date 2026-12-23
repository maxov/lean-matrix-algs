import Algorithms.Laplacian.Sampling.Quantile.Theory.Basic
import Foundations.Probability.InverseCDF

/-! Relate the search on unnormalized cumulative weights to the finite
inverse CDF law. The half-open bin convention skips all zero scores,
including entire plateaus at boundaries. -/
noncomputable section
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms RAMLib.Random Finset
variable {n R : ℕ} {v : Vec n} (hn : 0 < n)

def ticket (v : Vec n) (j : Fin R) :=
  InverseCDF.draw hn (cumulative (fun e => v e / ∑ i, v i)) j

theorem ticket_bin (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ i, v i) (j : Fin R) :
    InBin v (point j) (ticket hn v j) := by
  let P := weighted v nn pos
  let u : Set.Ico (0:ℝ) 1 := ⟨point j,unit j⟩
  let i := P.select u
  have h := (P.correct u i).mp rfl
  change cumulative v i.val / (∑ e, v e) ≤ point j ∧
    point j < cumulative v (i.val+1) / ∑ e, v e at h
  let p := fun e => v e / ∑ a, v a
  have eq (l : ℕ) : cumulative p l = cumulative v l / ∑ e, v e := by
    simp only [cumulative,p,sum_div,ite_div,zero_div]
  have pick : ticket hn v j = i := by
    exact InverseCDF.interior hn (p := p) (fun e => div_nonneg (nn _) pos.le)
      (ε := 0) (fun _ _ _ => by simp [p]) i j
      (by rw [eq,add_zero]; exact h.1) (by rw [eq,sub_zero]; exact h.2)
  rw [pick,InBin,show cum v n = ∑ e, v e by simp [cum]]
  exact ⟨(div_le_iff₀ pos).mp h.1,(lt_div_iff₀ pos).mp h.2⟩

theorem ticket_positive (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ i, v i) (j : Fin R) :
    0 < v (ticket hn v j) := by
  obtain ⟨lo,hi⟩ := ticket_bin hn nn pos j
  rw [succ] at hi
  exact pos_of_lt_add_right (lo.trans_lt hi)

theorem ticket_cut (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ i, v i) (j : Fin R) (l : ℕ) :
    point j * cum v n < cum v (l+1) ↔ (ticket hn v j).val ≤ l := by
  have mono' : Monotone (cum v) := cumulative_mono nn
  obtain ⟨lo,hi⟩ := ticket_bin hn nn pos j
  exact ⟨fun lt => le_of_not_gt fun h => lt.not_ge ((mono' h).trans lo),
    fun le => hi.trans_le (mono' (Nat.succ_le_succ le))⟩

end GraphAlgorithms.Quantile
