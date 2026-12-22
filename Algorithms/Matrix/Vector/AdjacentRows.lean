import Algorithms.Matrix.Vector.Axpy
import Algorithms.Machine.Algebraic.Literal

/-! In-place operations on adjacent rows. Both operations move the
cursor to the next row and preserve the row length. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p : ℕ} {s : D} {x y : Vec n}

def advanceRow : Block := .op (.alu .wordAdd 4 ![4,2])

def scaleRow (c : ℚ) : Block :=
  .seq (.op (.const 7 (.rational c))) (.seq scale advanceRow)

def addNext (c : ℚ) : Block :=
  .seq (.op (.alu .wordAdd 5 ![4,2])) <| .seq (.op (.const 15 (.rational c)))
    (.seq axpy advanceRow)

structure RowCursor (n p : ℕ) (s : D) : Prop extends Bounds s n where
  ptr : s.regs 4 = .inl p

theorem RowCursor.scaleRow (h : RowCursor n p s) (c : ℚ) (fit : p+n < 2^w) (hx : Holds s p x) :
    ∃ t, ExecWithin w (Kernel.scaleRow c) s t (n*8+5) ∧ RowCursor n (p+n) t ∧
      Holds t p ((c:ℝ) • x) ∧ Outside s t p n := by
  let d := s.set 7 (.inr (c:ℝ))
  obtain ⟨u,go,_,out,keep,fr⟩ := scale_spec (s := d) (w := w) (c := (c:ℝ))
    ⟨h.one,h.len⟩ h.ptr rfl (by omega) fit.le hx
  have size := (keep 2 (by decide)).trans h.len
  have next := exec_wordAdd (dst := 4) ((keep 4 (by decide)).trans h.ptr) size fit
  exact ⟨_,((exec_rational (dst := 7) w c).within.seq (go.within.seq next.within)).mono
    (by omega),⟨⟨(keep 1 (by decide)).trans h.one,size⟩,rfl⟩,out,fr⟩

theorem RowCursor.addNext (h : RowCursor n p s) (c : ℚ) (fit : p+n+n < 2^w)
    (hx : Holds s p x) (hy : Holds s (p+n) y) :
    ∃ t, ExecWithin w (Kernel.addNext c) s t (n*11+6) ∧ RowCursor n (p+n) t ∧
      Holds t p (x+(c:ℝ) • y) ∧ Outside s t p n := by
  have addr := exec_wordAdd (dst := 5) h.ptr h.len (by omega : p+n < 2^w)
  let d := s.set 5 (.inl (p+n))
  let v := d.set 15 (.inr (c:ℝ))
  obtain ⟨u,go,_,out,keep,fr⟩ := axpy_spec (s := v) (w := w) (η := (c:ℝ))
    ⟨h.one,h.len⟩ h.ptr rfl rfl (by omega) (by omega) fit.le (by omega) hx hy
  have size := (keep 2 (by decide)).trans h.len
  have next := exec_wordAdd (dst := 4) ((keep 4 (by decide)).trans h.ptr) size (by omega : p+n < 2^w)
  have rate := exec_rational (s := d) (dst := 15) w c
  exact ⟨_,(addr.within.seq (rate.within.seq (go.within.seq next.within))).mono
    (by omega),⟨⟨(keep 1 (by decide)).trans h.one,size⟩,rfl⟩,out,fr⟩

end MatrixAlgorithms.Kernel
