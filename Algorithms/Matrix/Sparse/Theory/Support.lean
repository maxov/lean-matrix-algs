import Algorithms.Matrix.Sparse.MulVec.Theory
import Mathlib.Data.Fintype.EquivFin

/-! Encode a finite operator by any enumerated superset of its nonzeros.
The row and column sets can be strict subsets of the ambient types. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Matrix
variable {V W : Type} (U : Finset V) (A : Finset W) (S : Finset (V × W))
  (sub : ∀ p ∈ S, p.1 ∈ U ∧ p.2 ∈ A) (F : V → W → ℝ)

def pack (U : Finset V) (x : V → ℝ) : Vec U.card :=
  fun i => x (U.equivFin.symm i)

def ofSupport (sub : ∀ p ∈ S, p.1 ∈ U ∧ p.2 ∈ A) : COO U.card A.card S.card where
  row i := U.equivFin ⟨(S.equivFin.symm i).val.1,(sub _ (S.equivFin.symm i).property).1⟩
  col i := A.equivFin ⟨(S.equivFin.symm i).val.2,(sub _ (S.equivFin.symm i).property).2⟩
  value i := F (S.equivFin.symm i).val.1 (S.equivFin.symm i).val.2

variable [Fintype W]

theorem ofSupport_mul (x : W → ℝ) (nz : ∀ u ∈ U, ∀ v, F u v ≠ 0 → (u,v) ∈ S) :
    (ofSupport U A S F sub).matrix *ᵥ pack A x =
      pack U (fun u => ∑ v, F u v * x v) := by
  classical
  ext i
  rw [mul_apply]
  let u := (U.equivFin.symm i).val
  let f (p : V × W) := if u = p.1 then F p.1 p.2 * x p.2 else 0
  have decode : ∑ l, (if i = (ofSupport U A S F sub).row l then
      (ofSupport U A S F sub).value l * pack A x ((ofSupport U A S F sub).col l) else 0) =
      ∑ p ∈ S, f p := by
    rw [← sum_attach S f]
    apply Fintype.sum_equiv S.equivFin.symm
    intro l
    have eq (v : ↥U) : i = U.equivFin v ↔ u = v.val := by
      rw [← U.equivFin.symm.injective.eq_iff,Equiv.symm_apply_apply,Subtype.ext_iff]
    simp [ofSupport,pack,f,eq]
  rw [decode]
  let T := univ.image fun v : W => (u,v)
  have eq : ∑ p ∈ S, f p = ∑ p ∈ T, f p := by
    apply Eq.trans (b := ∑ p ∈ S ∪ T, f p)
    · apply sum_subset subset_union_left
      rintro ⟨v,w⟩ _ no
      unfold f
      dsimp only
      split
      next e =>
        subst v
        rw [not_not.mp (mt (nz u (U.equivFin.symm i).property w) no),zero_mul]
      rfl
    symm
    apply sum_subset subset_union_right
    rintro ⟨v,w⟩ _ no
    simp [T] at no
    simp [f,no]
  rw [eq]
  unfold T
  rw [sum_image (by intro v _ w _ h; exact (Prod.mk.inj h).2)]
  simp [f,u,pack]

end MatrixAlgorithms.COO
