import Algorithms.Solvers.Chebyshev.Fit

/-! Repeated entries and a singular direction. The equality case
of the relative tolerance test must stop after one pass. -/
noncomputable section
namespace Tests.ChebyshevSparse
open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.Chebyshev
open MatrixAlgorithms.Chebyshev.RAM
open SparseFactor (Compatible family)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped Matrix

private def matrix : COO 2 2 2 := ⟨fun _ => 0,fun _ => 0,fun _ => 1⟩

private def job : Problem.Factored :=
  Problem.factored matrix [] ![2,0] ![4,0] ![0,7] (ε := 1/2) (by norm_num)

private theorem compatible : Compatible [] ![2,0] matrix.matrix := by
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro x i h
    fin_cases i
    · norm_num at h
    · norm_num [SparseFactor.run,COO.mul_apply,matrix,Fin.sum_univ_two]
  intro u
  simp [SparseFactor.run,SparseFactor.transposed,SparseFactor.quad,
    SparseFactor.diagEnergy,dotProduct,COO.mul_apply,matrix,Fin.sum_univ_two]
  constructor <;> nlinarith [sq_nonneg (u 0)]

private theorem passes : job.count = 1 := by
  apply stopIndex_eq
  · norm_num [job,Problem.factored,weight]
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  norm_num [job,Problem.factored,weight]

private theorem answer : Problem.answer triples family job = [3,7] := by
  rw [Problem.answer,passes,iterate,solve_one]
  have value : (![0,7] : Vec 2) + ((1:ℝ) + 1/3)⁻¹ •
      ((2:ℝ) • SparseFactor.divide (n := 2) ![2,0] (![4,0] - matrix.matrix *ᵥ ![0,7])) = ![3,7] := by
    funext i
    fin_cases i <;> norm_num [SparseFactor.divide,Matrix.vecHead,Matrix.vecTail,
      COO.mul_apply,matrix,Fin.sum_univ_two]
  exact congrArg List.ofFn value

example : ∃ t, ExecutesSlice (M := real) 8 ((Problem.program triples family).program 0)
      (.initList (.inl 0) ((Problem.encoding triples family).encode job))
      [.inl 2,.inr 3,.inr 7] t ∧ t ≤ 285 := by
  have time : Problem.budget triples family job ≤ 285 := by
    rw [Problem.budget,charge,passes,Finset.sum_range_one]
    decide
  obtain ⟨t,run,h⟩ := (Problem.solve_run triples family job
    (by decide : (Problem.program triples family).size < 2^8) (by decide)).1
  rw [answer] at run
  exact ⟨t,run,h.trans time⟩

example {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 5 ≤ w) :
    InputFits w ((Problem.encoding triples family).encode job) ∧
    ∃ (v : Vec 2) (t : ℕ), ExecutesSlice (M := real) w ((Problem.program triples family).program 0)
      (.initList (.inl 0) ((Problem.encoding triples family).encode job))
      (vectorEnc.encode (List.ofFn v)) t ∧ t ≤ 519 ∧
      ∀ y, matrix.matrix *ᵥ y = ![4,0] →
        Real.sqrt (SparseFactor.quad matrix.matrix (v-y)) ≤
          1/2 * Real.sqrt (SparseFactor.quad matrix.matrix (![0,7]-y)) := by
  have symm : matrix.matrixᵀ = matrix.matrix := matrix.matrix_swap.symm
  obtain ⟨v,t,run,time,_,ok⟩ := Problem.factored_run matrix ![4,0] ![0,7]
    (ε := 1/2) (p := 1) (by norm_num) (by norm_num) symm compatible hw
  exact ⟨Problem.factored_fits job hw,v,t,run,time,ok⟩

end Tests.ChebyshevSparse
