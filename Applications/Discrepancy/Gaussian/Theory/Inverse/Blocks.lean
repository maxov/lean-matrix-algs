import Applications.Discrepancy.Gaussian.Theory.Realify

/-! An arbitrary inverse of the doubled matrix gives a complex
right inverse in its first block column. This also handles the case
where both total inverses must be zero. -/
namespace MatrixDiscrepancy.Gaussian.Exact
open Matrix
noncomputable section

variable {n : ℕ} {A B : Table n}

theorem right_of_blocks {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ}
    (h : blocks A * M = 1) : IsUnit (A.map embed).det := by
  rw [← fromBlocks_toBlocks M,blocks,fromBlocks_multiply,Matrix.neg_mul,← sub_eq_add_neg,
    ← fromBlocks_one (l := Fin n) (m := Fin n),fromBlocks_inj] at h
  let B : Table n := Matrix.of fun i j => (M.toBlocks₁₁ i j,M.toBlocks₂₁ i j)
  exact isUnit_det_of_right_inverse (B := B.map embed) (right_iff.mpr ⟨h.1,h.2.2.1⟩)

theorem blocks_inverse (A : Table n) : (blocks A)⁻¹ = blocks (inverse A) := by
  by_cases h : IsUnit (A.map embed).det
  · exact inv_eq_right_inv (right_blocks (by rw [inverse_correct,mul_nonsing_inv _ h]))
  have h' : ¬ IsUnit (blocks A).det := fun g => h (right_of_blocks (mul_nonsing_inv _ g))
  have nul := inverse_correct A
  rw [nonsing_inv_apply_not_isUnit _ h] at nul
  have z (i j : Fin n) : inverse A i j = (0,0) := (embed_zero _).mp (congrFun (congrFun nul i) j)
  have a : (inverse A).map Prod.fst = 0 := Matrix.ext fun i j => by simp [z]
  have b : (inverse A).map Prod.snd = 0 := Matrix.ext fun i j => by simp [z]
  rw [nonsing_inv_apply_not_isUnit _ h',blocks,a,b,neg_zero,fromBlocks_zero]

def doubled (A : Table n) : Matrix (Fin (n+n)) (Fin (n+n)) ℚ :=
  reindex finSumFinEquiv finSumFinEquiv (blocks A)

theorem doubled_inverse (A : Table n) : (doubled A)⁻¹ = doubled (inverse A) := by
  rw [doubled,inv_reindex,blocks_inverse]; rfl

end
end MatrixDiscrepancy.Gaussian.Exact
