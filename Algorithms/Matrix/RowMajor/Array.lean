import Algorithms.Matrix.RowMajor.Theory
import Computation.Algebraic.Region

/-! View a flat field array as a matrix one row at a time. Neither
direction copies data. The width proof includes the one-past pointer. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {K : Type} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {m n p r w : ℕ} {s : Data (model K less) r} {A : Matrix (Fin m) (Fin n) K}

theorem flat_of_rows (fit : p+m*n < 2^w)
    (rows : ∀ (i : Fin m) (j : Fin n), s.mem (p+i.val*n+j.val) = .inr (A i j)) :
    ArrayAt s w p (flat A) := by
  refine ⟨fit,fun z => ?_⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [flat_apply]
  change s.mem (p+(j.val+n*i.val)) = _
  rw [show p+(j.val+n*i.val) = p+i.val*n+j.val by ring,rows]

theorem rowAt (h : ArrayAt s w p (flat A)) (i : Fin m) :
    ArrayAt s w (p+i.val*n) (A i) := by
  have le := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at le
  refine ⟨by have := h.fit; omega,fun j => ?_⟩
  have cell := h.cell (finProdFinEquiv (i,j))
  rw [flat_apply] at cell
  rw [show p+i.val*n+j.val = p+(j.val+n*i.val) by ring]
  exact cell

end MatrixAlgorithms.Dense
