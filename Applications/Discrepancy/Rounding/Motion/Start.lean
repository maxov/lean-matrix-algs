import Applications.Discrepancy.Rounding.Motion.Pair

/-! One exponent word and four scalar cells. Both input signs
and scales may have arbitrarily large reduced denominators. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}
variable {s t : X}

abbrev input : ValueEncoding Q Velocity :=
  (encProd encWord (encProd output output)).comap (fun a => (a.k,(a.x,a.r),(a.h,a.u))) (by
    rintro ⟨k,x,r,h,u,_,_,_⟩ ⟨l,y,s,g,v,_,_,_⟩ eq
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
    rfl)

def load : Prog :=
  .seq (.op (.load 9 0)) <| .seq (.op (.const 8 (.word 1))) <|
  .seq (.op (.load 13 8)) <| .seq (.op (.const 10 (.word 2))) <|
  .seq (.op (.load 14 10)) <| .seq (.op (.const 10 (.word 3))) <|
  .seq (.op (.load 15 10)) <| .seq (.op (.const 10 (.word 4))) (.op (.load 16 10))

def setup : Prog := .seq load prepare

theorem setup_spec (zero : s.regs 0 = .inl 0) (raw : OutputsSlice s.mem 0 (input.encode a))
    (fit : 4 < 2^w) (idx : a.k < 2^w) :
    ∃ t, Exec w setup s t (9+(growTime a.k+4)) ∧ Ready t a := by
  change OutputsSlice s.mem 0 [.inl a.k,.inr a.x,.inr a.r,.inr a.h,.inr a.u] at raw
  simp only [outputsSlice_cons] at raw
  obtain ⟨k,x,r,h,u,_⟩ := raw
  have aux : ∃ t, Exec w load s t 9 ∧ t.regs 9 = .inl a.k ∧ t.regs 8 = .inl 1 ∧
      t.regs 13 = .inr a.x ∧ t.regs 14 = .inr a.r ∧ t.regs 15 = .inr a.h ∧ t.regs 16 = .inr a.u :=
    ⟨_,thenDo 8 (exec_read zero k (Nat.two_pow_pos w) (decide_eq_true idx)) <|
      thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 6 (exec_read (a := 1) (v := .inr a.x) rfl (by exact x) (by omega) rfl) <|
      thenDo 5 (exec_word (by omega : 2 < 2^w)) <|
      thenDo 4 (exec_read (a := 2) (v := .inr a.r) rfl (by exact r) (by omega) rfl) <|
      thenDo 3 (exec_word (by omega : 3 < 2^w)) <|
      thenDo 2 (exec_read (a := 3) (v := .inr a.h) rfl (by exact h) (by omega) rfl) <|
      thenDo 1 (exec_word fit)
        (exec_read (a := 4) (v := .inr a.u) rfl (by exact u) fit rfl),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,go,len,one,x,r,h,u⟩ := aux
  obtain ⟨e,prep,mesh,step,f⟩ := prepare_spec len one idx
  exact ⟨_,go.seq prep,mesh,(f.reg _ (by decide)).trans x,(f.reg _ (by decide)).trans r,
    (f.reg _ (by decide)).trans h,(f.reg _ (by decide)).trans u,step⟩

end
end MatrixDiscrepancy.Algorithm.Motion
