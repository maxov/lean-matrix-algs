import Applications.Discrepancy.Projection.Matrix.Inv

/-! Reserve arrays relative to the start of the weighted transpose.
After inversion, its temporary columns can be reused for the two
remaining products. Three words precede the final square matrix. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin n) (Fin k) ℚ}
    {v : Fin d → ℚ}

def gramPtr (p k d : ℕ) := p+d*k
def invPtr (p k d : ℕ) := gramPtr p k d+k*k
def prodPtr (p k d : ℕ) := invPtr p k d+k*k
def matrixPtr (p k d : ℕ) := prodPtr p k d+d*k+3
def last (p k d : ℕ) := matrixPtr p k d+d*d+k+k*k

structure Space (w p q k d : ℕ) : Prop where
  weights : 1+d ≤ q
  packed : q+k*d ≤ p
  room : last p k d < 2^w
  gram : k*k*d < 2^w
  product : d*d*k < 2^w

namespace Space
variable (h : Space w p q k d)
include h

theorem out : matrixPtr p k d+d*d < 2^w := by
  have := h.room
  unfold last at this
  omega

theorem prod : prodPtr p k d+d*k < 2^w := by
  have := h.out
  unfold matrixPtr at this
  omega

theorem inv : Elimination.Space w k (gramPtr p k d) (invPtr p k d) := by
  refine ⟨le_rfl,?_⟩
  have := h.room
  unfold last matrixPtr prodPtr at this
  unfold Elimination.scratch
  omega

theorem dim : k < 2^w := h.inv.fits.1
theorem cols : d < 2^w := by
  have := h.inv.room
  have := h.packed
  have := h.weights
  unfold invPtr gramPtr at *
  omega

theorem unit : 1 < 2^w := by
  have := h.inv.room
  have := h.packed
  have := h.weights
  unfold invPtr gramPtr at *
  omega

theorem gramEnd : gramPtr p k d+k*k < 2^w :=
  (Nat.le_add_right ..).trans_lt h.inv.room

theorem leftEnd : p+d*k < 2^w := (Nat.le_add_right ..).trans_lt h.gramEnd

theorem productFit : d*k*k < 2^w := by
  rw [show d*k*k = k*k*d by ring]
  exact h.gram

end Space

structure Sources (s : X) (p q k d : ℕ) : Prop where
  one : s.regs 25 = .inl 1
  cols : s.regs 27 = .inl d
  src : s.regs 30 = .inl q
  rows : s.regs 31 = .inl k
  dst : s.regs 33 = .inl p

structure Locations (s : X) (p q k d : ℕ) : Prop extends Sources s p q k d where
  gram : s.regs 35 = .inl (gramPtr p k d)
  inv : s.regs 36 = .inl (invPtr p k d)
  prod : s.regs 37 = .inl (prodPtr p k d)
  mat : s.regs 38 = .inl (matrixPtr p k d)

theorem Locations.keep (l : Locations s p q k d) (f : High s t) : Locations t p q k d :=
  ⟨⟨(f 25 (by decide)).trans l.one,
    (f 27 (by decide)).trans l.cols,
    (f 30 (by decide)).trans l.src,
    (f 31 (by decide)).trans l.rows,
    (f 33 (by decide)).trans l.dst⟩,
    (f 35 (by decide)).trans l.gram,
    (f 36 (by decide)).trans l.inv,
    (f 37 (by decide)).trans l.prod,
    (f 38 (by decide)).trans l.mat⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
