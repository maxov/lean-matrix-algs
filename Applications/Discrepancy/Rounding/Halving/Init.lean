import Applications.Discrepancy.Rounding.Halving.Loop

/-! Compute the first quadratic threshold from the budget word.
The zero-budget extension uses total division. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

def init : Prog :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.load 12 0)) <| .seq (.op (.load 8 1)) <| .seq (.op (.load 3 2)) <|
  .seq (.op (.const 4 (.word 3))) <| .seq (.op (.const 5 (.word 0))) <|
  .seq (.op (.const 6 (.word 0))) <| .seq (.op (.const 7 (.rational 1))) <|
  .seq (.op (.const 10 (.rational 4))) <| .seq (.op (.alu .toField 12 ![12])) <|
  .seq (.op (.const 9 (.rational 8000))) <| .seq (.op (.alu .mul 12 ![9,12])) <|
  .seq (.op (.const 9 (.rational 1))) (checkedDiv 9 12 13)

theorem first (B : ℕ) : 1/(8000*(B:ℚ)) = decrease B 2 := by
  unfold decrease
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem init_spec (zero : s.regs 0 = .inl 0) (raw : OutputsSlice s.mem 0 (input.encode (B,v,ls)))
    (hb : B < 2^w) (room : 3+(rows ls).length < 2^w) :
    ∃ t, Exec w init s t 18 ∧ Lane t B 2 v ls.length 3 0 0 ∧ OutputsSlice t.mem 3 (rows ls) := by
  change OutputsSlice s.mem 0 (.inl B :: .inr v :: .inl ls.length :: rows ls) at raw
  rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at raw
  obtain ⟨b,value,len,cells⟩ := raw
  have count := length_le ls
  have fit : ls.length < 2^w := by omega
  let a := ((((s.set 1 (.inl 1)).set 2 (.inl 2)).set 12 (.inl B)).set 8 (.inr v)).set 3 (.inl ls.length)
  let d := (((((a.set 4 (.inl 3)).set 5 (.inl 0)).set 6 (.inl 0)).set 7 (.inr 1)).set 10
    (.inr 4)).set 12 (.inr (B:ℚ))
  let e := ((d.set 9 (.inr 8000)).set 12 (.inr (8000*(B:ℚ)))).set 9 (.inr 1)
  obtain ⟨t,div,out,_,f⟩ := checkedDiv_spec (s := e) (a := 9) (b := 12) (flag := 13)
    (x := 1) (y := 8000*(B:ℚ)) w rfl rfl (by decide) (by decide)
  have go : Exec w init s t 18 :=
    thenDo 17 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 16 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 15 (exec_read (a := 0) (v := .inl B) (by exact zero) (by exact b)
      (Nat.two_pow_pos w) (decide_eq_true hb)) <|
    thenDo 14 (exec_read (a := 1) (v := .inr v) rfl (by exact value) (by omega) rfl) <|
    thenDo 13 (exec_read (a := 2) (v := .inl ls.length) rfl (by exact len)
      (by omega) (decide_eq_true fit)) <|
    thenDo 12 (exec_word (by omega : 3 < 2^w)) <| thenDo 11 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 10 (exec_word (Nat.two_pow_pos w)) <| thenDo 9 exec_one <|
    thenDo 8 (Rational.exec_literal w 4) <| thenDo 7 (exec_toField (i := B) rfl hb) <|
    thenDo 6 (Rational.exec_literal w 8000) <|
    thenDo 5 (exec_mul (x := 8000) (y := (B:ℚ)) rfl rfl) (exec_one.seq div)
  rw [first] at out
  exact ⟨_,go,⟨⟨(f.reg _ (by decide)).trans zero,f.reg _ (by decide),f.reg _ (by decide),
    f.reg _ (by decide),f.reg _ (by decide),out,f.reg _ (by decide)⟩,f.reg _ (by decide),
    f.reg _ (by decide),f.reg _ (by decide),f.reg _ (by decide)⟩,by rw [f.mem_eq]; exact cells⟩

end
end MatrixDiscrepancy.StepCount.Halving
