import Algorithms.Laplacian.Schur.Theory.Chain

/-! Eliminate one endpoint of a unit edge twice, then solve the remaining
one-dimensional zero matrix by full elimination. -/
noncomputable section
namespace Tests.Laplacian.Recursive
open GraphAlgorithms.Schur Matrix
open MatrixAlgorithms (Vec)

private def A : Mat 2 := !![1,-1;-1,1]
private def l : List (Fin 2) := [0,0]
private def e : Fin 1 ≃ {i : Fin 2 // i ∉ l} where
  toFun _ := ⟨1,by decide⟩
  invFun _ := 0
  left_inv i := Subsingleton.elim _ _
  right_inv i := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · simp [l] at hi
    rfl

private theorem network : Network A := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num [A] at *
  intro i
  fin_cases i <;> norm_num [shift, A, Fin.sum_univ_two]

private def leaf := Chain.direct (Partial.reduced A l e) [0]
private def chain := Chain.nested A l e leaf 1 1 1

private theorem valid : Chain.Valid chain A (1/2) (3/2) := by
  have done : Complete [(0 : Fin 1)] := by intro i; fin_cases i; simp
  have small : (0:ℝ) < 1/2 := by norm_num
  have stop : MatrixAlgorithms.Chebyshev.stopIndex zero_lt_one le_rfl small = 1 := by
    apply MatrixAlgorithms.Chebyshev.stopIndex_eq
    · norm_num [MatrixAlgorithms.Chebyshev.weight]
    intro i hi
    interval_cases i
    norm_num [MatrixAlgorithms.Chebyshev.weight]
  have symm (x y : Vec 2) : dotProduct (A *ᵥ x) y = dotProduct (A *ᵥ y) x := by
    have sym : Aᵀ = A := Matrix.ext fun i j => network.symm j i
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sym]
  have v := Chain.Valid.nested network zero_lt_one le_rfl small (by norm_num) symm
    (by simp) (Chain.Valid.direct (Partial.network l e network) done) zero_lt_one le_rfl
  norm_num [stop] at v
  exact v

example : MatrixAlgorithms.Chebyshev.Spectrum A.mulVecLin chain.action (1/2) (3/2) :=
  valid.spectrum

private theorem outer_length : (build A l).ops.length = 1 := by
  simp [build, advance, edits, record, l, A, separate, schur, List.finRange_succ]

private theorem leaf_length :
    (build (Partial.reduced A l e) [0]).ops.length = 0 := by
  simp [build, advance, edits, record, List.finRange_succ]

-- Each outer step uses two matrix queries (one at each dimension) and
-- two elementary edits (one in each direction). The repeated pivot adds none.
example (b x : Vec 2) (k : ℕ) :
    (Chain.iterate (fun _ => (1,0)) (0,1) chain A b x (1/2) (3/2) k).2 =
      (2*k,2*k) := by
  rw [Chain.iterate_eq]
  simp [Chain.cost, chain, leaf, outer_length, leaf_length, Prod.mk_add_mk,
    Prod.smul_mk, mul_comm]

-- At unit prices, twice the dimension suffices as a local budget.
example : Chain.Geometric (fun _ => 1) (fun {n} _ => 2*n) 1 chain A := by
  simp [Chain.Geometric, chain, leaf, outer_length, leaf_length]

end Tests.Laplacian.Recursive
