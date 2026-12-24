import Algorithms.Solvers.SDP.Theory.Margin

/-!
# One pencil for a finite family of matrix inequalities

Stack the constant matrices and each coefficient on the block diagonal.
Subtracting a scalar identity commutes with this operation, so a common
margin on the family is equivalent to the same margin on the single
pencil. Empty families and blocks of order zero require no special case
in the specification.
-/
namespace MatrixAlgorithms.SDP.System
open Matrix
variable {d m n : ℕ}

def join (A : Block m ℚ) (B : Block n ℚ) : Block (m+n) ℚ :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem join_symm {A : Block m ℚ} {B : Block n ℚ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (join A B)ᵀ = join A B := by
  simp [join,transpose_submatrix,fromBlocks_transpose,hA,hB]

def pair (P : Pencil d m) (Q : Pencil d n) : Pencil d (m+n) :=
  ⟨join P.base Q.base,fun i => join (P.coeff i) (Q.coeff i),
    join_symm P.base_symm Q.base_symm,fun i => join_symm (P.coeff_symm i) (Q.coeff_symm i)⟩

private theorem psd_pair (A : Block m ℝ) (B : Block n ℝ) :
    (fromBlocks A 0 0 B).PosSemidef ↔ A.PosSemidef ∧ B.PosSemidef := by
  constructor
  · intro h
    exact ⟨h.submatrix Sum.inl,h.submatrix Sum.inr⟩
  · rintro ⟨ha,hb⟩
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨IsHermitian.fromBlocks ha.1 (by simp) hb.1,?_⟩
    intro x
    simpa [fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type] using
      add_nonneg (ha.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
        (hb.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem pair_margin (P : Pencil d m) (Q : Pencil d n) (r : ℝ) (x : Fin d → ℝ) :
    (pair P Q).Margin r x ↔ P.Margin r x ∧ Q.Margin r x := by
  have h : ((pair P Q).value x - r • 1).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (P.value x - r • 1) 0 0 (Q.value x - r • 1) := by
    ext (i|i) (j|j) <;>
      simp [pair,join,Pencil.value,Matrix.sum_apply,Matrix.one_apply,Fin.ext_iff] <;> intro <;> omega
  rw [Pencil.Margin,← posSemidef_submatrix_equiv finSumFinEquiv,h,psd_pair]
  rfl

def orderSum : System d → ℕ
  | [] => 0
  | B :: L => B.order + orderSum L

def stack : (L : System d) → Pencil d (orderSum L)
  | [] => ⟨0,fun _ => 0,rfl,fun _ => rfl⟩
  | B :: L => pair B.pencil (stack L)

theorem stack_margin (L : System d) (r : ℝ) (x : Fin d → ℝ) :
    (stack L).Margin r x ↔ Margin L r x := by
  induction L with
  | nil =>
    have h : ((stack ([] : System d)).value x - r • 1) = 0 := by
      ext i
      exact Fin.elim0 i
    simp [Pencil.Margin,h,PosSemidef.zero,Margin]
  | cons B L ih =>
    rw [stack,pair_margin,ih]
    simp [Margin]

theorem stack_feasible (L : System d) (x : Fin d → ℝ) :
    (stack L).Feasible x ↔ Feasible L x := by
  simpa [Pencil.margin_zero,Margin,Feasible] using stack_margin L 0 x

end MatrixAlgorithms.SDP.System
