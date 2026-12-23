import Algorithms.Solvers.ConjugateGradient.Sparse

/-! The second pass has zero residual. Both checked divisions still
execute safely and the scalar answer remains exactly three. -/
noncomputable section
namespace Tests.ConjugateGradientRAM
open RAMLib Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.ConjugateGradient
open MatrixAlgorithms.ConjugateGradient.RAM

private def scalar : Input Diag (fun m n => PLift (m = n)) :=
  ⟨1,⟨rfl,fun _ => 4⟩,⟨rfl⟩,0,fun _ => 12,2⟩

private theorem spectral :
    Chebyshev.Spectrum (diagonal.action scalar.a) (unit.action scalar.d) 4 4 := by
  change Chebyshev.Spectrum
    (Matrix.diagonal (fun _ : Fin 1 => (4:ℝ))).mulVecLin LinearMap.id 4 4
  refine ⟨by norm_num,le_rfl,?_,?_,?_,?_⟩
  · intro x y
    simp [Matrix.mulVec_diagonal,dotProduct]
    ring
  · intro x y; exact dotProduct_comm _ _
  · intro x
    simp [Matrix.mulVec_diagonal,dotProduct]
    nlinarith [sq_nonneg (x 0)]
  intro x
  simp [Matrix.mulVec_diagonal,dotProduct]
  constructor <;> nlinarith

private theorem output : answer diagonal unit scalar = [3] := by
  have sol : diagonal.action scalar.a (fun _ => 3) = scalar.b := by
    change (Matrix.diagonal (fun _ : Fin 1 => (4:ℝ))).mulVec (fun _ => 3) = fun _ => 12
    funext i
    rw [Matrix.mulVec_diagonal]
    norm_num
  have eq := exact_solution (admissible_of_spectrum spectral) sol scalar.x (by decide : scalar.n ≤ scalar.k)
  let x : Vec 1 := (current diagonal unit scalar scalar.k).x
  change (Matrix.diagonal (fun _ : Fin 1 => (4:ℝ))).mulVec x = fun _ => 12 at eq
  have val := congrFun eq 0
  rw [Matrix.mulVec_diagonal] at val
  change 4*x 0 = 12 at val
  change List.ofFn (n := 1) x = _
  simp [List.ofFn_succ]
  linarith

example :
    (∃ t, ExecutesSlice (M := real) 8 ((program diagonal unit).program 0)
      (.initList (.inl 0) ((enc diagonal unit).encode scalar)) [.inl 1,.inr 3] t ∧ t ≤ 331) ∧
    ∀ fuel, Clock.Space (M := real) 8 ((program diagonal unit).program 0) fuel
      (.initList (.inl 0) ((enc diagonal unit).encode scalar)) 202 := by
  obtain ⟨⟨j,run,time⟩,space⟩ := solve_run diagonal unit scalar
    (by decide : (program diagonal unit).size < 2^8) (by decide) (by decide)
  have fees : ∀ i < scalar.k, cost diagonal unit scalar i ≤ 24 := by
    intro i _; exact le_rfl
  rw [output] at run
  exact ⟨⟨j,run,time.trans (envelope diagonal unit scalar fees)⟩,space _ fees⟩

private def repeated : COO 2 2 2 := ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩

-- The sparse interface needs no spectral endpoints or upper bound on
-- the condition number. The matrix has a nontrivial nullspace.
open scoped Matrix in
example {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 5 ≤ w) :
    let z := RAM.sparse repeated 0 ![4,0]
    InputFits w ((enc triples unit).encode z) ∧
    ∃ (v : Vec 2) (j : ℕ), ExecutesSlice (M := real) w ((program triples unit).program 0)
      (.initList (.inl 0) ((enc triples unit).encode z)) (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ 587 ∧ repeated.matrix *ᵥ v = ![4,0] := by
  obtain ⟨fit,v,j,run,cost,_,answer⟩ := sparse_exact repeated 0 ![4,0] hw
  refine ⟨fit,v,j,run,cost,answer repeated.matrix_swap.symm ?_ ⟨![2,7],?_⟩⟩
  · intro y
    simp [dotProduct,COO.mul_apply,repeated]
    nlinarith [sq_nonneg (y 0)]
  funext i
  fin_cases i <;> norm_num [COO.mul_apply,repeated,Fin.sum_univ_two]

end Tests.ConjugateGradientRAM
