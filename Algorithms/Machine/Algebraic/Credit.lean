module
public import Algorithms.Machine.Algebraic.Column
public import Algorithms.Machine.Algebraic.Arithmetic

/-! Destructive reads and additions for an indexed field column. Reuse
the effective address for the write. No ordering on keys is required. -/
@[expose] public section
namespace RAMLib.Algebraic.Column
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w b : ℕ} {s : Data (model K less) r} {base index amount tmp addr : Fin r}
    {α : Type*} [DecidableEq α] {loc : α → ℕ} {data : α → K} {x : α} {q : K}

def take (base index amount tmp addr : Fin r) : Code (model K less) r :=
  .seq (loadAt amount addr base index) <|
  .seq (.op (.const tmp (.rational 0))) (.op (.store addr tmp))

def credit (base index amount tmp addr : Fin r) : Code (model K less) r :=
  .seq (loadAt tmp addr base index) <|
  .seq (.op (.alu .add tmp ![tmp,amount])) (.op (.store addr tmp))

theorem take_spec (h : Column s (fun i => b+loc i) Sum.inr data)
    (inj : Function.Injective loc) (hb : s.regs base = .inl b) (hi : s.regs index = .inl (loc x))
    (fit : b+loc x < 2^w) (free : [amount,tmp,addr].Nodup) :
    ∃ t, Exec w (take base index amount tmp addr) s t 4 ∧ t.regs amount = .inr (data x) ∧
      Column t (fun i => b+loc i) Sum.inr (Function.update data x 0) ∧
      Frame (M := model K less) {amount,tmp,addr} {b+loc x} s t := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  let d := (s.set addr (.inl (b+loc x))).set amount (.inr (data x))
  let e := d.set tmp (.inr 0)
  have read := exec_loadFieldAt (tmp := addr) (dst := amount) hb hi fit (h x)
  have clear := exec_zero (w := w) (s := d) (dst := tmp)
  have addrAt : e.regs addr = .inl (b+loc x) := by
    simp [e,d,Data.set,Ne.symm free.1.2.1,Ne.symm free.2.1.1]
  have map : Function.Injective (fun i => b+loc i) := fun _ _ eq => inj (Nat.add_left_cancel eq)
  have col : Column e (fun i => b+loc i) Sum.inr data := h
  obtain ⟨t,store,out,fr⟩ := col.store (v := 0) (src := tmp) map addrAt
    (by simp [e,Data.set]) fit rfl
  refine ⟨t,read.seq (clear.seq store),(fr.reg _ (by simp)).trans ?_,out,?_,fr.mem⟩
  · simp [e,d,Data.set,free.1.1]
  intro j hj
  simp at hj
  rw [fr.reg _ (by simp)]
  simp [e,d,Data.set,hj]

theorem credit_spec (h : Column s (fun i => b+loc i) Sum.inr data)
    (inj : Function.Injective loc) (hb : s.regs base = .inl b) (hi : s.regs index = .inl (loc x))
    (value : s.regs amount = .inr q) (fit : b+loc x < 2^w) (free : [amount,tmp,addr].Nodup) :
    ∃ t, Exec w (credit base index amount tmp addr) s t 4 ∧
      Column t (fun i => b+loc i) Sum.inr (Function.update data x (data x+q)) ∧
      Frame (M := model K less) {tmp,addr} {b+loc x} s t := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  let d := (s.set addr (.inl (b+loc x))).set tmp (.inr (data x))
  let e := d.set tmp (.inr (data x+q))
  have read := exec_loadFieldAt (tmp := addr) (dst := tmp) hb hi fit (h x)
  have add := exec_add (w := w) (s := d) (a := tmp) (x := data x) (b := amount) (dst := tmp)
    (by simp [d,Data.set]) (by simp [d,Data.set,free.1.1,free.1.2.1,value] : d.regs amount = .inr q)
  have addrAt : e.regs addr = .inl (b+loc x) := by simp [e,d,Data.set,Ne.symm free.2.1.1]
  have map : Function.Injective (fun i => b+loc i) := fun _ _ eq => inj (Nat.add_left_cancel eq)
  have col : Column e (fun i => b+loc i) Sum.inr data := h
  obtain ⟨t,store,out,fr⟩ := col.store (v := data x+q) (src := tmp) map addrAt
    (by simp [e,Data.set]) fit rfl
  refine ⟨t,read.seq (add.seq store),out,?_,fr.mem⟩
  intro j hj
  simp at hj
  rw [fr.reg _ (by simp)]
  simp [e,d,Data.set,hj]

end RAMLib.Algebraic.Column
