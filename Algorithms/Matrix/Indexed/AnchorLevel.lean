import Algorithms.Matrix.Indexed.LevelScan
import Algorithms.Machine.Algebraic.SetSlice
import Algorithms.Machine.Memory.Scratch

/-! Insert a singleton before the ordinary partition levels. An
arbitrary input index can be the unique member of the first row. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {n p q r w : ℕ} {s : D}

def anchored : Block := .seq table (storeAt 0 10 7 15)

theorem anchored_spec (xs : List (Fin n → Fin n)) (cur : Cursor n 1 p q p xs.length s)
    (val : s.regs 14 = .inl (xs.length*n+1)) (idx : s.regs 15 = .inl r) (lt : r < n)
    (room : p+(xs.length+1)*(n+1) < 2^w) (before : q+xs.length*n ≤ p)
    (data : OutputsSlice s.mem q (xs.flatMap words)) :
    ∃ t, ExecWithin w anchored s t (xs.length*(n*8+12)+n*6+11) ∧
      OutputsSlice t.mem p ((blank n xs.length ++ rows 1 xs).set r (.inl 0)) ∧
      Outside s t p ((xs.length+1)*(n+1)) := by
  obtain ⟨d,go,dst,out,rest⟩ := table_spec xs cur val room before data
  have addr : p+r < p+(xs.length+1)*(n+1) := by rw [Nat.succ_mul]; omega
  have put := exec_storeWordAt (tmp := 10) dst ((Frame.saved go 15 rfl).trans idx)
    (addr.trans room) (by decide : (0 : Reg) ≠ 10) ((Frame.saved go 0 rfl).trans cur.zero)
    (Nat.two_pow_pos _)
  refine ⟨_,go.seq put.within,setSlice out r (.inl 0),?_⟩
  intro j hj
  exact (Function.update_of_ne (show j ≠ p+r by omega) _ _).trans (rest j hj)

end MatrixAlgorithms.Indexed.Levels
