import Algorithms.Matrix.Sparse.Diffusion.Source
import Algorithms.Matrix.Core.Copy
import Algorithms.Matrix.Indexed.Identity

/-! The two key arrays concatenate the original and reversed keys
in opposite order. Both end with the full diagonal. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}
local notation "Inv" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a Inv

def lengthWord : Block := .seq (.op (.store 4 19)) (.op (.alu .wordAdd 4 ![4,1]))

theorem lengthWord_spec : emit lengthWord [.inl (z+z+n)] 2 := by
  intro p s lo hi h ptr
  have := h.fit
  simp only [List.length_singleton] at hi ⊢
  have write := Exec.store (M := real) (x := s) (k := w) (src := 19) (addr := 4) (a := p)
    (by simp [address,ptr,show p < 2^w by omega]) (by rw [h.total]; exact decide_eq_true h.wide)
  let u := s.write p (s.regs 19)
  have inc := exec_wordAdd (x := u) (dst := 4) (a := 4) (b := 1) (u := p) (v := 1)
    ptr h.one (by omega : p+1 < 2^w)
  have run := (write.seq inc).within
  have rest : Outside s (u.set 4 (.inl (p+1))) p 1 :=
    fun j hj => Function.update_of_ne (by omega : j ≠ p) _ _
  refine ⟨_,run,h.after run (by rfl) lo hi rest,rfl,?_,rest⟩
  rw [outputsSlice_cons]
  exact ⟨(Function.update_self ..).trans h.total,by simp [OutputsSlice]⟩

def keyCells (f : Fin z → Fin n) : Cells := List.ofFn fun i => .inl (f i).val

def keys (r : Reg) : Block := advance (.seq (.op (.copy 2 12)) (Kernel.copy r))

theorem keys_spec {r : Reg} {f : Fin z → Fin n} {u : ℕ} (safe : Protected r) (ne : r ≠ 2)
    (read : ∀ s, Inv s → s.regs r = .inl u ∧ Indices s u f ∧ a ≤ u ∧ u+z < 2^w) :
    emit (keys r) (keyCells f) (7*z+4+1) := by
  apply advance_spec (k := z) (by simp [keyCells]) (by rfl)
  intro p s h ptr lo hi
  obtain ⟨base,data,high,fit⟩ := read s h
  have len := exec_copy (dst := 2) h.count (by omega : z < 2^w)
  let v := s.set 2 (.inl z)
  have := h.wide
  obtain ⟨t,go,_,out,keep,fr⟩ := copy_spec (s := v) (w := w) (z := fun i => .inl (f i).val)
    (src := r) (q := u) ⟨h.one,rfl⟩ ptr ((Function.update_of_ne ne _ _).trans base) safe
    (by omega) (by omega) fit.le (by omega) data (fun i => decide_eq_true (by omega : (f i).val < 2^w))
  refine ⟨t,(len.seq go).within.mono (by omega),(keep 4 (by decide)).trans ptr,
    keep 2 (by decide),?_,fr⟩
  intro i hi
  simpa [keyCells] using out ⟨i,by simpa [keyCells] using hi⟩

theorem rows_spec : emit (keys 15) (keyCells A.row) (7*z+4+1) :=
  keys_spec (u := a+1) (by decide) (by decide) fun _ h =>
    ⟨h.row,h.mat.row,by omega,h.bounds.2.1⟩

theorem cols_spec : emit (keys 16) (keyCells A.col) (7*z+4+1) :=
  keys_spec (u := a+columns z) (by decide) (by decide) fun _ h =>
    ⟨h.col,h.mat.col,by omega,h.bounds.2.2.1⟩

def diagonalKeys : Block := advance (.seq (.op (.copy 2 14)) Indexed.Levels.identity)

theorem diagonalKeys_spec : emit diagonalKeys (keyCells (n := n) id) (n*6+4+1) := by
  apply advance_spec (k := n) (by simp [keyCells]) (by rfl)
  intro p s h ptr lo hi
  have := h.fit
  have len := exec_copy (dst := 2) h.dim (by omega : n < 2^w)
  obtain ⟨t,go,out,keep,fr⟩ := Indexed.Levels.identity_spec (s := s.set 2 (.inl n)) (w := w)
    (n := n) ⟨h.one,rfl⟩ ptr (by omega) (by omega)
  exact ⟨t,(len.within.seq go).mono (by omega),(keep 4 (by decide)).trans ptr,keep 2 (by decide),out,fr⟩

end MatrixAlgorithms.COO.Diffusion
