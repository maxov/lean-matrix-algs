import Applications.Cut.Nonuniform.Digits.Loop

/-! Recover the digits directly from the reduced rational in register 12.
The caller supplies an output pointer and the word one. -/
namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.MeshRAM (slots)

variable {w p a k i : ℕ} {s b t : Scores.State} {z q : ℚ}

def setup : Block :=
  .seq (.op (.const 15 (.rational 0))) <| .seq (.op (.alu .add 19 ![20,15])) <|
  .seq (.op (.const 16 (.rational 1))) <| .seq (.op (.alu .div 16 ![16,27])) <|
  .seq (.op (.const 27 (.rational 1))) <| .seq (.op (.alu .add 18 ![27,27])) <|
  .seq (.op (.alu .add 17 ![18,27])) (.op (.alu .add 18 ![18,18]))

theorem setup_spec (w : ℕ) (ptr : s.regs 13 = .inl p) (inc : s.regs 1 = .inl 1)
    (arg : s.regs 20 = .inr (WeightRAM.product q : ℚ)) (den : s.regs 27 = .inr (q.den : ℚ)) :
    ∃ d, Exec w setup s d 8 ∧ Live d p (WeightRAM.product q) (1 / q.den) := by
  refine ⟨_,thenDo 7 exec_zero <| thenDo 6 (exec_add (x := (WeightRAM.product q : ℚ))
    (y := 0) (by exact arg) rfl) <| thenDo 5 exec_one <| thenDo 4 (exec_div (x := 1)
    (y := (q.den : ℚ)) rfl (by exact den) (Nat.cast_ne_zero.mpr q.den_ne_zero)) <|
    thenDo 3 exec_one <| thenDo 2 (exec_add (x := 1) (y := 1) rfl rfl) <|
    thenDo 1 (exec_add (x := 1+1) (y := 1) rfl rfl)
      (exec_add (x := 1+1) (y := 1+1) rfl rfl),⟨ptr,inc,rfl,rfl,rfl⟩,?_,?_,?_⟩ <;>
    norm_num [Data.set]

def digits : Block := .seq WeightRAM.parts (.seq setup loop)

def cost (q : ℚ) :=
  WeightRAM.partCost q+(8+(depth q*(bodyCost (WeightRAM.product q)+2)+2))

theorem digits_spec (ptr : s.regs 13 = .inl p) (inc : s.regs 1 = .inl 1)
    (arg : s.regs 12 = .inr q) (fit : p+(values q).length < 2^w) :
    ∃ d, ExecWithin w digits s d (cost q) ∧ Wrote s d p (values q) := by
  obtain ⟨b,get,num,den,f⟩ := WeightRAM.parts_spec w arg
  obtain ⟨c,start,live⟩ := setup_spec w ((f.reg 13 (by decide)).trans ptr)
    ((f.reg 1 (by decide)).trans inc) num den
  have g := Frame.scratch start.within {15,16,17,18,19,27} (by decide)
  rw [values_eq] at fit ⊢
  have small : WeightRAM.product q < 4^depth q := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨d,run,out⟩ := loop_spec live le_rfl small fit
  exact ⟨_,get.seq (start.within.seq run),out.before (g.mem_eq.trans f.mem_eq)⟩

end SC.Digits
