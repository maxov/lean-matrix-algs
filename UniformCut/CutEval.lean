import RealRAM.CutEval
import UniformCut.FiniteSum
import UniformCut.Sides

/-! The list-based cut guarantee and the RAM evaluator use the same scores.
The graph's edge indices distinguish parallel edges, even with equal endpoints. -/

namespace UniformCut.RAM
open RealRAM Sides
noncomputable section

variable {n m : ℕ}

theorem graph (G : RealRAM.Graph n m) (loopfree : ∀ e, G.src e ≠ G.dst e) :
    UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
  ⟨List.mem_finRange, List.mem_finRange, List.nodup_finRange _, List.nodup_finRange _, loopfree⟩

theorem indicator_eq (s : List (Fin n)) :
    Current.indicator s = Cut.indicator s.toFinset := by
  funext i
  simp [Current.indicator, Cut.indicator]

theorem cost_eq (G : RealRAM.Graph n m) (s : List (Fin n)) :
    cost (List.finRange m) G.weight G.src G.dst s = Cut.capacity G s.toFinset := by
  rw [cost, Current.capacity, CutCertificate.total_finRange, Cut.capacity]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : G.src e ∈ s <;> by_cases b : G.dst e ∈ s <;>
    simp [Current.incidence, Current.indicator, CutCertificate.mag_eq_abs, a, b]

theorem bal_eq (s : List (Fin n)) (hs : s.Nodup) :
    bal ℝ (List.finRange n) s = (Cut.balance s.toFinset : ℝ) := by
  have h : s.toFinset.card ≤ n := by simpa using s.toFinset.card_le_univ
  rw [Cut.balance, Nat.cast_min, Nat.cast_sub h, min_def]
  simp [bal, count, CutCertificate.total_finRange, CutCertificate.total_toFinset s hs]

theorem bal_pos_iff (s : List (Fin n)) (hs : s.Nodup) :
    0 < bal ℝ (List.finRange n) s ↔ Cut.Valid s.toFinset := by
  rw [bal_eq s hs, Nat.cast_pos, Cut.balance_pos]

theorem valid (S : Side ℝ (List.finRange n)) : Cut.Valid S.val.toFinset :=
  (bal_pos_iff _ S.property.1).mp S.property.2

/-- Represent any RAM competitor as a side. The choice of order does not affect the score. -/
def side (S : Finset (Fin n)) (hs : Cut.Valid S) : Side ℝ (List.finRange n) :=
  ⟨S.toList, S.nodup_toList, (bal_pos_iff _ S.nodup_toList).mpr (by simpa using hs)⟩

@[simp] theorem side_toFinset (S : Finset (Fin n)) (hs : Cut.Valid S) :
    (side S hs).val.toFinset = S := S.toList_toFinset

theorem value_eq (G : RealRAM.Graph n m) (S : Side ℝ (List.finRange n)) :
    value (List.finRange n) (List.finRange m) G.weight G.src G.dst S =
      Cut.expansion G S.val.toFinset := by
  rw [value, cost_eq, bal_eq _ S.property.1, Cut.expansion, div_eq_mul_inv]

/-- The membership vector is supplied in bank 1. Converting an output list to
that layout lies outside the evaluator's time bound. -/
theorem evaluate_spec (G : RealRAM.Graph n m) (S : Side ℝ (List.finRange n)) :
    Hoare Cut.evaluate (fun s => G.Stored s ∧ Holds 1 (Current.indicator S.val) s)
      (fun t => t.scalar 2 0 = cost (List.finRange m) G.weight G.src G.dst S.val ∧
        t.scalar 3 0 = bal ℝ (List.finRange n) S.val ∧
        t.scalar 4 0 = value (List.finRange n) (List.finRange m) G.weight G.src G.dst S)
      (Cut.time n m) := by
  simp only [indicator_eq, cost_eq, bal_eq _ S.property.1, value_eq]
  exact Cut.evaluate_spec G S.val.toFinset

end
end UniformCut.RAM
