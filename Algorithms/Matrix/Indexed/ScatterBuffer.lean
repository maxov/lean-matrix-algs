import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.Vector.Kernel
import Algorithms.Machine.Memory.Scratch

/-! Rescale a vector in place and scatter it into an uninitialized
buffer. The index array is read-only. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n w p q r : ℕ} {s : D} {x : Vec m} {f : Fin m → Fin n} {c : ℝ}

def scaleScatter : Block :=
  .seq scale <| .seq (.op (.copy 6 4)) <| .seq (.op (.copy 7 12)) <|
  .seq (.op (.copy 4 15)) <| .seq (.op (.copy 13 15)) scatterFresh

theorem scaleScatter_spec (head : Bounds s m) (src : s.regs 4 = .inl q)
    (rate : s.regs 7 = .inr c) (keys : s.regs 12 = .inl r)
    (rows : s.regs 14 = .inl n) (dest : s.regs 15 = .inl p)
    (data : Holds s q x) (ids : Indices s r f)
    (room : p+n < 2^w) (hq : q+m < 2^w) (hr : r+m < 2^w)
    (safe : q+m ≤ p ∨ p+n ≤ q) (sep : r+m ≤ p ∨ p+n ≤ r) (apart : q+m ≤ r ∨ r+m ≤ q) :
    ∃ t, Exec w scaleScatter s t (4*n+19*m+14) ∧
      Holds t p (scattered f (c • x) 0) ∧ t.regs 4 = .inl p ∧
      ∀ j, (j < q ∨ q+m ≤ j) → (j < p ∨ p+n ≤ j) → t.mem j = s.mem j := by
  obtain ⟨u,first,_,out,keep,mem⟩ := scale_spec head src rate (by omega : m < 2^w) (by omega) data
  have save := exec_copy (dst := 6) ((keep 4 (by decide)).trans src) (by omega : q < 2^w)
  let d := u.set 6 (.inl q)
  have load := exec_copy (s := d) (a := 12) (dst := 7) ((keep 12 (by decide)).trans keys)
    (by omega : r < 2^w)
  let e := d.set 7 (.inl r)
  have pos := (keep 15 (by decide)).trans dest
  have move := exec_copy (s := e) (a := 15) (dst := 4) pos (by omega : p < 2^w)
  let v := e.set 4 (.inl p)
  have cur := exec_copy (s := v) (a := 15) (dst := 13) pos (by omega : p < 2^w)
  obtain ⟨t,go,res,fr⟩ := scatterFresh_spec (s := v.set 13 (.inl p)) (q := q) (r := r)
    (index := f) (v := c • x) ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
    rfl rfl ((keep 14 (by decide)).trans rows) rfl rfl room hq hr safe sep
    (fun i => out i) (fun i => (mem _ (by omega)).trans (ids i))
  refine ⟨t,?_,res,(fr.reg 4 (by decide)).trans rfl,fun j hj lo =>
    (fr.mem j (by simp; omega)).trans (mem j hj)⟩
  rw [show 4*n+19*m+14 = (1+(m*8+2))+(1+(1+(1+(1+(4*n+m*11+7))))) by omega]
  exact first.seq (save.seq (load.seq (move.seq (cur.seq go))))

end MatrixAlgorithms.Kernel
