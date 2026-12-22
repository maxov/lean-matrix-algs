module
public import Algorithms.Machine.Algebraic.Credit
public import Algorithms.Machine.Algebraic.Select
public import Algorithms.Machine.Algebraic.Equality

/-! Credit both endpoints of a weighted pair precisely when they have
different keys. Setting the increment to zero on a collision keeps the
running time independent of the keys. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Column
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {r w b : ℕ} {s : Data real r} {base left right amount tmp addr : Fin r}
    {α : Type*} [DecidableEq α] {loc : α → ℕ} {data : α → ℝ} {x y : α} {q : ℝ}

def pairCredit (base left right amount tmp addr : Fin r) : Code real r :=
  .seq (setBitIf (.test .wordEq ![left,right]) amount false)
    (.seq (credit base left amount tmp addr) (credit base right amount tmp addr))

def pairValue (data : α → ℝ) (x y : α) (q : ℝ) (i : α) :=
  data i + if x = y then 0 else if x = i ∨ y = i then q else 0

theorem pairCredit_spec (h : Column s (fun i => b+loc i) Sum.inr data)
    (inj : Function.Injective loc) (hb : s.regs base = .inl b)
    (hx : s.regs left = .inl (loc x)) (hy : s.regs right = .inl (loc y))
    (value : s.regs amount = .inr q) (fx : b+loc x < 2^w) (fy : b+loc y < 2^w)
    (free : [amount,tmp,addr,base,left,right].Nodup) :
    ∃ t, Exec w (pairCredit base left right amount tmp addr) s t 10 ∧
      Column t (fun i => b+loc i) Sum.inr (pairValue data x y q) ∧
      Frame (M := real) {amount,tmp,addr} {b+loc x,b+loc y} s t := by
  obtain ⟨u,mask,val,e⟩ := setBitIf_spec false (wordEq_eval (by omega : loc x < 2^w)
    (by omega : loc y < 2^w) hx hy) value
  simp only [inj.eq_iff,Bool.false_eq_true,ite_false] at val
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  have distinct : [amount,tmp,addr].Nodup := by simp; tauto
  obtain ⟨v,a,out,f⟩ := (h.keep (t := u) (fun _ => congrFun e.mem_eq _)).credit_spec inj
    ((e.reg base (by simp; grind)).trans hb) ((e.reg left (by simp; grind)).trans hx)
    val fx distinct
  obtain ⟨t,c,done,g⟩ := out.credit_spec inj
    ((f.reg base (by simp; grind)).trans ((e.reg base (by simp; grind)).trans hb))
    ((f.reg right (by simp; grind)).trans ((e.reg right (by simp; grind)).trans hy))
    ((f.reg amount (by simp; grind)).trans val) fy distinct
  refine ⟨t,mask.seq (a.seq c),?_,((e.union f).union g).mono (by simp; grind) (by intro i hi; simp at hi ⊢; tauto)⟩
  intro i
  rw [done]
  simp only [Function.update_apply,pairValue]
  clear * - data i x y q
  split_ifs <;> grind

end RAMLib.Algebraic.Column
