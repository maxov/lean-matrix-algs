module
public import Algorithms.Machine.Algebraic.Column
public import Algorithms.Machine.Algebraic.Arithmetic

/-! Update a single indexed balance from a cached field value. One
temporary holds the difference and the other holds the address. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w b : ℕ} {s : Data (model K less) r} {base index cached amount tmp addr : Fin r}
    {α : Type*} {loc : α → ℕ} {data : α → K} {x : α} {q : K}

def deduct (base index cached amount tmp addr : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .sub tmp ![cached,amount])) (storeAt tmp addr base index)

theorem Column.deduct [DecidableEq α] (h : Column s (fun i => b+loc i) Sum.inr data)
    (inj : Function.Injective loc) (hb : s.regs base = .inl b) (hi : s.regs index = .inl (loc x))
    (bal : s.regs cached = .inr (data x)) (amt : s.regs amount = .inr q)
    (fit : b+loc x < 2^w) (free : base ≠ tmp ∧ index ≠ tmp ∧ tmp ≠ addr) :
    ∃ t, Exec w (Algebraic.deduct base index cached amount tmp addr) s t 3 ∧
      Column t (fun i => b+loc i) Sum.inr (Function.update data x (data x-q)) ∧
      Frame (M := model K less) {tmp,addr} {b+loc x} s t := by
  let m := s.set tmp (.inr (data x-q))
  have sub := exec_sub (w := w) (dst := tmp) bal amt
  have wr := exec_storeFieldAt (s := m) (tmp := addr) (src := tmp) (base := base) (index := index)
    (by simp [m,Data.set,free.1,hb]) (by simp [m,Data.set,free.2.1,hi]) fit free.2.2
    (x := data x-q) (by simp [m,Data.set])
  have inject : Function.Injective (fun i => b+loc i) := fun _ _ eq => inj (Nat.add_left_cancel eq)
  refine ⟨_,sub.seq wr,h.update inject ?_ ?_,?_,?_⟩
  · simp [Data.write]
  · intro j hj
    simp [Data.write,Data.set,m,hj]
  · intro i hi
    simp at hi
    simp [Data.write,Data.set,m,hi]
  intro j hj
  simp at hj
  simp [Data.write,Data.set,m,hj]

end RAMLib.Algebraic
