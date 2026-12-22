import Algorithms.Laplacian.Solve.Theory.Projection
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Cholesky
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Solve

/-! Identify the sparse correction with half the pseudoinverse
correction on the centered subspace, including singular pivots. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open Matrix MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Laplacian
variable {F : Raw n n} {C : Mat n}

theorem inverse_right (enc : Encodes F C) (u : Vec n) :
    Cᵀ *ᵥ MatrixAlgorithms.SparseFactor.run (transposed F.ops) u = u := by
  have inj : Function.Injective Cᵀ.mulVecLin := by
    intro x y e
    exact (enc.inverse x).symm.trans
      ((congrArg (MatrixAlgorithms.SparseFactor.run (transposed F.ops)) e).trans (enc.inverse y))
  obtain ⟨x,rfl⟩ := LinearMap.surjective_of_injective inj u
  rw [Matrix.mulVecLin_apply,enc.inverse]

theorem inverse_forward (enc : Encodes F C) (u : Vec n) :
    C *ᵥ MatrixAlgorithms.SparseFactor.run F.ops u = u := by
  funext i
  have p := adjoint F.ops u (Cᵀ *ᵥ Pi.single i 1)
  rw [enc.inverse,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,dotProduct_single,
    dotProduct_single,mul_one,mul_one] at p
  exact p

theorem half_solve (enc : Encodes F C) (ok : Approximates G (1/2) F) :
    Graph.HalfSolve G (ldlt F C) (action F.ops F.pivot) := by
  have comp := compatible G ok
  constructor
  · simp [ldlt,transpose_mul,Matrix.mul_assoc]
  · intro v
    constructor
    · intro zero
      have lo := (matrix_bound G enc ok v).1
      rw [quad,zero,dotProduct_zero] at lo
      exact G.lap_zero_of_energy (le_antisymm (by linarith) (G.energy_nonneg _))
    intro zero
    have hi := (ok (Cᵀ *ᵥ v)).2
    rw [enc.inverse,Graph.energy,zero,dotProduct_zero,mul_zero] at hi
    have eq : diagEnergy F.pivot (Cᵀ *ᵥ v) = 0 := le_antisymm (by linarith)
      (Finset.sum_nonneg fun i _ => mul_nonneg (enc.nonneg _) (sq_nonneg _))
    have aux : diagonal (fun i => F.pivot i / 2) *ᵥ (Cᵀ *ᵥ v) = 0 := by
      funext i
      rw [mulVec_diagonal,Pi.zero_apply]
      have t := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (enc.nonneg j) (sq_nonneg ((Cᵀ *ᵥ v) j)))).mp eq i (Finset.mem_univ _)
      rcases mul_eq_zero.mp t with a|b
      · rw [a,zero_div,zero_mul]
      rw [sq_eq_zero_iff.mp b,mul_zero]
    rw [ldlt,← mulVec_mulVec,← mulVec_mulVec,aux,mulVec_zero]
  intro v
  let z := MatrixAlgorithms.SparseFactor.run F.ops (G.lap *ᵥ v)
  have eq : diagonal (fun i => F.pivot i / 2) *ᵥ SparseFactor.divide F.pivot z = (1/2:ℝ) • z := by
    funext i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,SparseFactor.divide]
    by_cases h : F.pivot i = 0
    · rw [show z i = 0 from comp.zero v i h,zero_div,mul_zero,mul_zero]
    field_simp
  change ldlt F C *ᵥ MatrixAlgorithms.SparseFactor.run (transposed F.ops)
    (SparseFactor.divide F.pivot z) = _
  rw [ldlt,← mulVec_mulVec,inverse_right enc,← mulVec_mulVec,eq,mulVec_smul,inverse_forward enc]

theorem centered_answer (G : Graph n m) (b : Vec n) (p : ℕ)
    (sum : ∑ i, b i = 0) (F : Raw n n) :
    Graph.centering n *ᵥ Refinement.answer (problem G b p) F =
      G.paperIteration (Graph.projected (action F.ops F.pivot)) b (4*p) := by
  let a := problem G b p
  let v : ℕ → Vec n := Preconditioned.iterate Edges.shiftedLap family (Refinement.task a F)
  apply Graph.centered_iteration (v := v) sum rfl _ (4*p)
  intro i
  change richardson (system G 0).mulVecLin (action F.ops F.pivot) b 0 1 (i+1) = _
  rw [richardson,Function.iterate_succ_apply',one_smul]
  change v i + action F.ops F.pivot (b - system G 0 *ᵥ v i) = _
  rw [show system G 0 = G.lap by simp [system],← neg_sub (G.lap *ᵥ v i),map_neg,← sub_eq_add_neg]

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
