import Algorithms.Cut.Nonuniform.Reduction.Theory.EndToEnd
import Algorithms.Machine.Randomness.Sampling.Tape

/-! The flat fair-bit supply has exactly the distribution of the arrays
used in the finite probability proof. Unused suffixes have no effect. -/
namespace SC.Tapes
open Cslib
variable {m n k : ℕ}

def rows (m n : ℕ) (l : List Bool) (i : Fin m) (j : Fin n) : Bool :=
  l[(finProdFinEquiv (i,j)).val]?.getD false

def reshape (m n : ℕ) : (Fin (m*n) → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun f i j := f (finProdFinEquiv (i,j))
  invFun g t := g (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  left_inv f := funext fun i => congrArg f (finProdFinEquiv.apply_symm_apply i)
  right_inv g := by funext i j; simp

theorem rows_ofFn (f : Fin (m*n) → Bool) : rows m n (List.ofFn f) = reshape m n f := by
  funext i j
  have lt := (finProdFinEquiv (i,j)).isLt
  rw [rows,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact lt), List.getElem_ofFn]
  rfl

theorem distribution (le : m*n ≤ k) (E : (Fin m → Fin n → Bool) → Prop) :
    (((BitString.uniformList k).map (rows m n)).toOuterMeasure {w | E w}).toReal = prob E := by
  classical
  have read : rows m n = rows m n ∘ List.take (m*n) := by
    funext l i j
    simp only [rows,Function.comp_apply,List.getElem?_take,ite_eq_left (finProdFinEquiv (i,j)).isLt]
  rw [read,← PMF.map_comp,BitString.uniformList_take le,BitString.toOuterMeasure_map_uniformList_toReal,
    ← prob_comp_equiv (reshape m n) E]
  simp only [Set.mem_ofPred_eq,rows_ofFn,prob,av, RAMLib.Random.mean,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]

end SC.Tapes
