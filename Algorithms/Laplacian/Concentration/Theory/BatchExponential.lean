import Algorithms.Laplacian.Concentration.Theory.EdgeExponential
import Algorithms.Laplacian.Concentration.Theory.BatchVariance

/-! Tensorize the one-edge bound over the actual finite tape. Swapping
one position with a fresh independent draw preserves the product law. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n d : ℕ} {w : Vec d} {s r : ℝ} {H : Mat n}

def law (w : Vec d) (p : Pair d) := GraphAlgorithms.CliqueSample.mass w p.1 p.2

theorem law_nn (hw : ∀ i, 0 < w i) (p : Pair d) : 0 ≤ law w p :=
  (GraphAlgorithms.CliqueSample.distribution w (Nat.zero_lt_of_lt p.1.isLt) hw).1 _ _

theorem law_sum (hw : ∀ i, 0 < w i) (i : Fin d) : ∑ p, law w p = 1 := by
  rw [Fintype.sum_prod_type]
  exact (GraphAlgorithms.CliqueSample.distribution w (Nat.zero_lt_of_lt i.isLt) hw).2

private def swap (i : Fin d) : Equiv.Perm (Tape d × Pair d) :=
  Function.Involutive.toPerm (fun a => (Function.update a.1 i a.2, a.1 i)) (by
    rintro ⟨t,p⟩
    simp)

private theorem balance (w : Vec d) (i : Fin d) (t : Tape d) (p : Pair d) :
    prob w (Function.update t i p) * law w (t i) = prob w t * law w p := by
  change (∏ j, law w (Function.update t i p j)) * _ = (∏ j, law w (t j)) * _
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => law w (t j)) (mem_univ i),
    Function.update_self]
  have eq : (∏ j ∈ univ.erase i, law w (Function.update t i p j)) =
      ∏ j ∈ univ.erase i, law w (t j) :=
    prod_congr rfl fun _ h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [eq]
  ring

theorem resample (hw : ∀ i, 0 < w i) (i : Fin d) (f : Tape d → ℝ) :
    avg w f = avg w (fun t => ∑ p, law w p * f (Function.update t i p)) := by
  let g := fun a : Tape d × Pair d => prob w a.1 * law w a.2 * f a.1
  have eq := Equiv.sum_comp (swap i) g
  have left (t : Tape d) (p : Pair d) :
      g (swap i (t,p)) = prob w t * (law w p * f (Function.update t i p)) := by
    change prob w (Function.update t i p) * law w (t i) * _ = _
    rw [balance,mul_assoc]
    rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [left,← mul_sum] at eq
  rw [avg,avg,eq]
  simp only [g,← sum_mul,← mul_sum,law_sum hw i,mul_one]

theorem batch_mgf (hw : ∀ i, 0 < w i) (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r)
    {Z : Pair d → Mat n} (sym : ∀ p, (Z p).IsHermitian) (thin : ∀ p, Band (1/r) (Z p))
    (base : H.IsHermitian) (S : Finset (Fin d)) :
    avg w (fun t => phi (H + ∑ i ∈ S, adjusted s (Z (t i)) (meanMat (law w) Z))) ≤ phi H := by
  induction S using Finset.induction_on with
  | empty => simp [Moment.const hw]
  | @insert i S fresh ih =>
    let Y := fun p => adjusted s (Z p) (meanMat (law w) Z)
    rw [resample hw i]
    refine le_trans (Moment.mono hw ?_) ih
    intro t
    have herm : (∑ j ∈ S, Y (t j)).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_sum]
      exact sum_congr rfl fun j _ =>
        ((sym_smul (sym (t j)) s).sub (sym_smul (mean_herm (law w) sym) (s+1/4))).eq
    refine le_trans (le_of_eq ?_)
      (edge_mgf (law_nn hw) (law_sum hw i) hs large sym thin (base.add herm))
    refine sum_congr rfl fun p _ => ?_
    have eq : (∑ j ∈ S, Y (Function.update t i p j)) = ∑ j ∈ S, Y (t j) :=
      sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => fresh (e ▸ hj))]
    change law w p * phi (H + ∑ j ∈ insert i S, Y (Function.update t i p j)) = _
    rw [sum_insert fresh,eq,Function.update_self,add_comm (Y p),← add_assoc]

end
end GraphAlgorithms.Elim.MGF
