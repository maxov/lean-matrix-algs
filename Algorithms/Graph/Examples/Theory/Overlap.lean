import Algorithms.Graph.Electrical.Theory.Cut
import Algorithms.Graph.Sweep.Theory.Order
import Mathlib.Tactic.FinCases

/-! The two spectral conditions on page 15 can hold simultaneously.
The centered mode has Laplacian eigenvalue 2/3 and walk eigenvalue 3/5. -/
namespace GraphAlgorithms.Sweep.Checks
open Matrix Finset
open MatrixAlgorithms (Vec)
noncomputable section

def thirdEdge : Graph 2 1 :=
  ⟨![0], ![1], ![1/3], by intro i; fin_cases i; norm_num⟩

theorem third_resolvent (x : Vec 2) (hx : ∑ i, x i = 0) :
    GraphAlgorithms.Electrical.P thirdEdge *ᵥ x = (3/5 : ℝ) • x := by
  rw [Fin.sum_univ_two] at hx
  symm
  apply GraphAlgorithms.Electrical.unique
  rw [add_mulVec, one_mulVec, Graph.lap_apply, Graph.transpose_apply]
  ext i
  fin_cases i <;> norm_num [Graph.gather, Graph.flux, thirdEdge, Fin.sum_univ_one] <;> linarith

theorem third_fast : GraphAlgorithms.Electrical.Fast thirdEdge := by
  intro x hx
  rw [third_resolvent x hx, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem third_sweep : Sweep.Best thirdEdge ![-1,1] {0} ∧ Cut.expansion thirdEdge {0} = 1/3 := by
  constructor
  · let π : Sweep.Order 2 := Equiv.refl _
    have sorted : Monotone ((![-1,1] : Vec 2) ∘ π) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [π, Fin.le_def] at *
    have gap : Sweep.Gap ![-1,1] π 1 := ⟨0,1,rfl,rfl,by norm_num [π]⟩
    rw [show ({0} : Finset (Fin 2)) = Sweep.side π 1 by unfold π; decide]
    apply Sweep.best_of_min sorted gap
    intro k hk
    obtain ⟨lo,hi⟩ := hk.bounds
    rw [show k = 1 by omega]
  · rw [Cut.expansion, show Cut.balance ({0} : Finset (Fin 2)) = 1 by decide,
      Cut.capacity, Fin.sum_univ_one, ite_eq_right (by decide)]
    norm_num [thirdEdge]

theorem overlap : GraphAlgorithms.Electrical.Fast thirdEdge ∧
    ∃ x : Vec 2, x ≠ 0 ∧ (∑ i, x i) = 0 ∧ thirdEdge.energy x ≤ dotProduct x x ∧
      Sweep.Best thirdEdge x {0} := by
  refine ⟨third_fast, ![-1,1], ?_, ?_, ?_, third_sweep.1⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · norm_num [Fin.sum_univ_two]
  · rw [Graph.energy_eq, Fin.sum_univ_one]
    norm_num [thirdEdge, dotProduct, Fin.sum_univ_two]

end
end GraphAlgorithms.Sweep.Checks
