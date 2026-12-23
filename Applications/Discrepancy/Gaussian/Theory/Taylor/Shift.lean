import Applications.Discrepancy.Gaussian.Theory.Taylor.Weights

/-! A cached characteristic polynomial suffices for every scale
comparison. This identity holds before imposing Hermitian or positivity
hypotheses and includes the imaginary part of each coefficient. -/
namespace MatrixDiscrepancy.Gaussian.Exact.Translation
open Matrix
variable {n m i j k : ℕ} {x : ℚ} {A : Table n}

open Polynomial

private noncomputable def toComplex : G →+ ℂ where
  toFun := embed
  map_zero' := (embed_zero _).mpr rfl
  map_add' a b := by apply Complex.ext <;> simp [embed]

private theorem embed_val (A : Table n) (j : Fin (n+1)) :
    embed (coeffRun A)[j.val] = (A.map embed).charpoly.coeff j.val := coeffRun_correct A j

theorem coefficient (A : Table n) (x : ℚ) (j : Fin (n+1)) :
    accum (coeffRun A) x j.val (n+1) = (coeffRun (A - scalarR n x))[j.val] := by
  have he : (A - scalarR n x).map embed = A.map embed - Matrix.scalar (Fin n) (x : ℂ) := by
    rw [← scalarR_eq]
    exact Matrix.ext fun i j => embed_sub _ _
  apply sub_eq_zero.mp
  apply (embed_zero _).mp
  rw [embed_sub,sub_eq_zero,embed_val _ j,he,Matrix.charpoly_sub_scalar,
    ← taylor_apply,taylor_coeff,hasseDeriv_apply,Polynomial.sum_over_range _ (by simp),
    charpoly_natDegree_eq_dim,Fintype.card_fin,eval_finsetSum]
  change toComplex (∑ k ∈ Finset.range (n+1), term (coeffRun A) x j.val k) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have lt := Finset.mem_range.mp hk
  have e : toComplex (term (coeffRun A) x j.val k) =
      (weight x j.val k : ℂ) * embed (coeffRun A)[k] := by
    apply Complex.ext <;> simp [toComplex,term,lt,embed,Complex.mul_re,Complex.mul_im]
  rw [e,show embed (coeffRun A)[k] = (A.map embed).charpoly.coeff k from embed_val A ⟨k,lt⟩,eval_monomial]
  unfold weight
  push_cast
  ring

def check (v : Vector G m) (x : ℚ) :=
  (List.finRange m).all fun j => nonnegative (accum v x j.val m)

theorem check_eq (A : Table n) (x : ℚ) :
    check (coeffRun A) x = psd (scalarR n x-A) := by
  unfold check psd
  simp only [neg_sub,coefficient]
  rfl

theorem scale_eq (A : Table n) (q : ℚ) :
    check (coeffRun A) (q*q) = scaleTest A q := by rw [check_eq,scaleTest,sq]

theorem psd_eq (A : Table n) : check (coeffRun (-A)) 0 = psd A := by
  have zero : scalarR n 0 = 0 := by ext i j <;> simp [scalarR]
  rw [check_eq,zero,zero_sub,neg_neg]

end MatrixDiscrepancy.Gaussian.Exact.Translation
