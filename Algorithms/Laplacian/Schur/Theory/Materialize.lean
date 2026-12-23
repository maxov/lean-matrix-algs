import Algorithms.Laplacian.Schur.Theory.Halving

/-!
# Materializing a recursive preconditioner

The parent can use the matrix of the child action for every call. The
two-step recurrence at the inner target only needs two products with
this matrix, one product with the reduced network, and a linear
combination. At the leaf there is just a scalar division.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Halving
open Matrix MatrixAlgorithms.SparseFactor
open MatrixAlgorithms (Vec)
open MatrixAlgorithms.Chebyshev (solve_one solve_zero solve_succ_succ inverseAction
  inverseAction_apply Spectrum)
variable {n : ℕ} (A : Mat n)

def dense := (chain A).action.toMatrix'

theorem dense_spectrum (h : Network A) :
    Spectrum A.mulVecLin (dense A).mulVecLin (lower n) (upper n) := by
  rw [dense,LinearMap.mulVecLin_toMatrix']
  exact (valid_chain A h).spectrum

theorem leaf (A : Mat 1) (i j : Fin 1) : dense A i j = 1 / A i j := by
  have unique (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  rw [dense,LinearMap.toMatrix'_apply,chain,dite_eq_left (by decide : 1 < 2),Chain.action,
    unique i,unique j]
  have mat : (build A (List.finRange 1)).mat 0 0 = A 0 0 := by
    simp [show List.finRange 1 = [0] by decide,build,advance,separate]
  have ops : (build A (List.finRange 1)).ops = [] := by
    simp [show List.finRange 1 = [0] by decide,build,advance,edits,record]
  rw [ops]
  change (Pi.single 0 1 : Vec 1) 0 / (build A (List.finRange 1)).mat 0 0 = _
  rw [mat,Pi.single_eq_same]

def alpha (n : ℕ) : ℚ := if n < 2 then 1 else 60/41
def beta (n : ℕ) : ℚ := if n < 2 then 0 else 18/41

def correction (A C : Mat n) (x : Vec n) :=
  let y := C *ᵥ x
  (alpha n : ℝ) • y - (beta n : ℝ) • (C *ᵥ (A *ᵥ y))

theorem correction_eq (x : Vec n) :
    correction A (dense A) x = inverseAction A.mulVecLin (chain A).action
      (lower n) (upper n) (inner n).index x := by
  rw [inverseAction_apply,count]
  simp only [correction,dense,LinearMap.toMatrix'_mulVec]
  by_cases small : n < 2
  · rw [ite_eq_left small,solve_one]
    norm_num [alpha,beta,lower,upper,small,smul_smul]
  rw [ite_eq_right small,solve_succ_succ _ _ _ _ _ _ 0]
  simp only [solve_one,solve_zero,map_zero,sub_zero,zero_add,map_sub,map_smul]
  funext i
  norm_num [alpha,beta,lower,upper,small,MatrixAlgorithms.Chebyshev.weight,
    Pi.smul_apply,smul_eq_mul]
  ring

/-- Produce a column from a basis vector. The surviving prefix is
corrected by the child, and each pivot in the suffix is divided exactly
with value zero assigned to division by a zero pivot. -/
theorem column (many : 2 ≤ n) (i : Fin n) :
    let B := Spokes.trim A ⟨0,by omega⟩
    let l := order n
    let S := Partial.reduced B l (keep n)
    let ops := (build B l).ops
    let y := run ops (Pi.single i 1)
    let x := correction S (dense S) (Partial.gather l (keep n) y)
    run (transposed ops) (Partial.scatter B l (keep n) y x) = fun j => dense A j i := by
  dsimp only
  rw [correction_eq,dense,chain.eq_def A,dite_eq_right (not_lt.mpr many),Chain.action]
  rfl

end GraphAlgorithms.Schur.Halving
