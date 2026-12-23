import Algorithms.Solvers.Chebyshev.Accuracy
import Algorithms.Solvers.Chebyshev.Work

/-! Exact test thresholds and assembled RAM outputs. -/
noncomputable section
namespace Tests.ChebyshevRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.Chebyshev MatrixAlgorithms.Chebyshev.RAM

private def scalar : Problem Diag Diag :=
  ⟨1,⟨rfl,fun _ => 2⟩,⟨rfl,fun _ => 1⟩,0,fun _ => 6,
    2,2,1/2,by norm_num,le_rfl,by norm_num⟩

private theorem passes : scalar.count = 1 := by
  apply stopIndex_eq
  · norm_num [scalar,weight]
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  norm_num [scalar,weight]

private theorem output : Problem.answer diagonal diagonal scalar = [3] := by
  rw [Problem.answer,passes,iterate,solve_one]
  change List.ofFn (fun i : Fin 1 => ((0 : Vec 1) +
    ((2:ℝ) + 2)⁻¹ • ((2:ℝ) • (Matrix.diagonal (fun _ : Fin 1 => (1:ℝ))).mulVec
    ((fun _ : Fin 1 => (6:ℝ)) - (Matrix.diagonal (fun _ : Fin 1 => (2:ℝ))).mulVec 0))) i) = _
  norm_num [List.ofFn_succ,Matrix.mulVec_diagonal]

example :
    ∃ t, ExecutesSlice (M := real) 8 ((Problem.program diagonal diagonal).program 0)
      (.initList (.inl 0) ((Problem.encoding diagonal diagonal).encode scalar)) [.inl 1,.inr 3] t ∧
      t ≤ 152 := by
  have time : Problem.budget diagonal diagonal scalar ≤ 152 := by
    rw [Problem.budget,charge,passes,Finset.sum_range_one]
    decide
  obtain ⟨t,run,h⟩ := (Problem.solve_run diagonal diagonal scalar
    (by decide : (Problem.program diagonal diagonal).size < 2^8) (by decide)).1
  rw [output] at run
  exact ⟨t,run,h.trans time⟩

example {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G) (he : 1 ≤ z.ε) :
    Problem.answer A B z = List.ofFn z.x ∧ Problem.budget A B z = 4*z.n+43 := by
  have zero : z.count = 0 := stopIndex_zero z.positive z.ordered z.tolerance he
  simp [Problem.answer,Problem.budget,charge,zero,iterate,Problem.raw]
  rfl

example {F G : Shape} (A : Family F) (B : Family G) (z : Input F G) (hk : z.k = 0) :
    answer A B z = List.ofFn z.x ∧ budget A B z = 4*z.n+37 := by
  simp [answer,budget,charge,iterate,hk,solve_zero]

end Tests.ChebyshevRAM
