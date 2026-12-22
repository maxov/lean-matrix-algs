module
public import Algorithms.Machine.Algebraic.Exchange.Translate

/-! Lower indirect instructions without changing the source registers
used for addresses or values, even when they coincide. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

def step (p q k : ℕ) : Op M r → Code M (r+1)
  | .load d a => .seq (translate p q k a) (.op (.load (low r d) (Fin.last r)))
  | .store a i => .seq (translate p q k a) (.op (.store (Fin.last r) (low r i)))
  | op => .op (Registers.op (low r) op)

def compiler (p q k : ℕ) : Lowering (Op M r) (Cond M r) (Op M (r+1)) (Cond M (r+1)) :=
  ⟨step p q k,fun _ => .skip,Registers.test (low r)⟩

theorem size (c : Code M r) : ((compiler p q k).compile c).size ≤ 24*c.size := by
  apply Lowering.size _ 23
  · intro op
    cases op <;> exact of_decide_eq_true rfl
  exact fun _ => of_decide_eq_true rfl

theorem Holds.instruction (h : Holds p q k x s) (sep : p+k ≤ q) (room : q+k < 2^w)
    {op : Op M r} (run : op.eval w x = some y) :
    ∃ t, ExecWithin w (step p q k op) s t 24 ∧ Holds p q k y t := by
  cases op <;> simp only [Op.eval,model,Data.put,Data.move,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at run
  · obtain ⟨v,eq,ok,rfl⟩ := run
    refine ⟨_,⟨1,by decide,.op ?_⟩,h.put _ v⟩
    simp only [instructionSet,Registers.op,Op.eval,model,Data.put,Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some,Option.some.injEq]
    exact ⟨v,eq,ok,rfl⟩
  · obtain ⟨ok,rfl⟩ := run
    refine ⟨_,⟨1,by decide,.op ?_⟩,h.put _ _⟩
    simp only [instructionSet,Registers.op,Op.eval,model,Data.move,h.regs,ok,ite_true]
  · rename_i o d args
    obtain ⟨v,ok,val,rfl⟩ := run
    refine ⟨_,⟨1,by decide,.op ?_⟩,h.put _ v⟩
    have inputs : s.regs ∘ (low r ∘ args) = x.regs ∘ args := funext fun i => h.regs (args i)
    simp only [instructionSet,Registers.op,Op.eval,model,Data.put,inputs,Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some,Option.some.injEq]
    exact ⟨v,ok,val,rfl⟩
  · rename_i d a
    obtain ⟨i,addr,ok,rfl⟩ := run
    obtain ⟨eq,fit⟩ := Spill.address_eq addr
    obtain ⟨t,⟨_,le,go⟩,next,idx⟩ := h.translate sep room eq fit
    exact ⟨_,⟨_,by omega,go.seq (exec_read idx (next.mem i) (bound room fit) ok)⟩,next.put d _⟩
  rename_i a d
  obtain ⟨i,addr,ok,rfl⟩ := run
  obtain ⟨eq,fit⟩ := Spill.address_eq addr
  obtain ⟨t,⟨_,le,go⟩,next,idx⟩ := h.translate sep room eq fit
  have write := Exec.store (x := t) (k := w) (addr := Fin.last r) (src := low r d)
    (a := atIndex p q k i) (by simp [model,address,idx,bound room fit])
    (by rw [next.regs]; exact ok)
  rw [next.regs] at write
  exact ⟨_,⟨_,by omega,go.seq write⟩,next.write sep i _⟩

end RAMLib.Algebraic.Exchange
