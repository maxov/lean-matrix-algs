import Applications.Discrepancy.Gaussian.Theory.Exact

/-! Represent a matrix over Gaussian rationals by its action on
real and imaginary parts. The left column of blocks recovers the
original matrix. -/
namespace MatrixDiscrepancy.Gaussian.Exact
open Matrix
noncomputable section

variable {n : ℕ} {A B : Table n}

def blocks (A : Table n) :=
  fromBlocks (A.map Prod.fst) (-(A.map Prod.snd)) (A.map Prod.snd) (A.map Prod.fst)

theorem right_iff :
    A.map embed * B.map embed = 1 ↔
      A.map Prod.fst * B.map Prod.fst - A.map Prod.snd * B.map Prod.snd = 1 ∧
      A.map Prod.snd * B.map Prod.fst + A.map Prod.fst * B.map Prod.snd = 0 := by
  simp only [← Matrix.ext_iff]
  simp only [Complex.ext_iff,Matrix.mul_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.map_apply,Matrix.zero_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,embed,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [forall_and]
  apply and_congr <;> apply forall_congr' <;> intro i <;> apply forall_congr' <;> intro j <;>
    by_cases e : i = j <;>
    simp [Matrix.one_apply,e,add_comm,← Rat.cast_mul,← Rat.cast_sum,← Rat.cast_add,
      ← Rat.cast_sub]
  norm_cast

theorem right_blocks (h : A.map embed * B.map embed = 1) : blocks A * blocks B = 1 := by
  obtain ⟨a,b⟩ := right_iff.mp h
  unfold blocks
  rw [fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_neg,
    ← sub_eq_add_neg,a,b,← neg_add,add_comm _ (A.map Prod.snd * _),b,
    neg_zero,add_comm,← sub_eq_add_neg,a,fromBlocks_one]

end
end MatrixDiscrepancy.Gaussian.Exact
