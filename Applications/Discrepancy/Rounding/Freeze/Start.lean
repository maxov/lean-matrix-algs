import Applications.Discrepancy.Rounding.Freeze.Loop

/-! Read the exponent and length, and derive the step from the
exponent. No eligibility data is supplied. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

abbrev input : ValueEncoding Q (ℕ × List ℚ) := encProd encWord Rational.vector
abbrev output : ValueEncoding Q (ℕ × ℚ) := encProd encWord Rational.scalar

def setup : Prog :=
  .seq (.op (.load 9 0)) <| .seq (.op (.const 8 (.word 1))) <|
  .seq (.op (.load 2 8)) <| .seq (.op (.const 1 (.word 2))) <|
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 4 (.rational 0))) <|
  .seq (.op (.const 20 (.rational 1))) <| .seq (.op (.const 21 (.rational 0)))
    (.op (.alu .neg 22 ![20]))

theorem unpack (raw : OutputsSlice s.mem 0 (input.encode (k,l))) :
    s.mem 0 = .inl k ∧ s.mem 1 = .inl l.length ∧ OutputsSlice s.mem 2 (l.map Sum.inr) := by
  have eq : Rational.scalar.encode = (fun x => [Sum.inr (α := ℕ) x]) :=
    funext fun x => encField_encode x
  simp only [input,encProd_encode,encWord_encode,Rational.vector,encList_encode,
    show (encField (K := ℚ) (less := fun x y => some (decide (x < y)))).encode =
      (fun x => [Sum.inr (α := ℕ) x]) from eq,← List.map_eq_flatMap,
    List.singleton_append,outputsSlice_cons] at raw
  exact raw

def beginScan : Prog := .seq setup Motion.prepare

theorem begin_spec (zero : s.regs 0 = .inl 0) (raw : OutputsSlice s.mem 0 (input.encode (k,l)))
    (fit : k < 2^w) (room : 2+l.length < 2^w) :
    ∃ t, Exec w beginScan s t (9+(Motion.growTime k+4)) ∧ Ready t k l.length 0 ∧
      OutputsSlice t.mem 2 (l.map Sum.inr) := by
  obtain ⟨idx,len,cells⟩ := unpack raw
  have aux : ∃ t, Exec w setup s t 9 ∧ Ready (t.set 17 (.inr (dt k))) k l.length 0 ∧
      t.regs 9 = .inl k ∧ t.regs 8 = .inl 1 ∧ t.mem = s.mem :=
    ⟨_,thenDo 8 (exec_read zero idx (Nat.two_pow_pos w) (decide_eq_true fit)) <|
      thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 6 (exec_read (a := 1) (v := .inl l.length) rfl (by exact len) (by omega)
        (decide_eq_true (by omega : l.length < 2^w))) <|
      thenDo 5 (exec_word (by omega : 2 < 2^w)) <|
      thenDo 4 (exec_word (Nat.two_pow_pos w)) <| thenDo 3 exec_zero <|
      thenDo 2 exec_one <| thenDo 1 exec_zero (exec_neg (x := 1) rfl),
      ⟨zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨d,go,g,arg,one,mem⟩ := aux
  obtain ⟨t,run,_,val,f⟩ := Motion.prepare_spec arg one fit
  exact ⟨_,go.seq run,⟨(f.reg _ (by decide)).trans g.zero,(f.reg _ (by decide)).trans g.src,
    (f.reg _ (by decide)).trans g.len,(f.reg _ (by decide)).trans g.idx,
    (f.reg _ (by decide)).trans g.val,(f.reg _ (by decide)).trans g.one,val,
    (f.reg _ (by decide)).trans g.unit,(f.reg _ (by decide)).trans g.nil,
    (f.reg _ (by decide)).trans g.neg⟩,by rw [f.mem_eq,mem]; exact cells⟩

end
end MatrixDiscrepancy.Algorithm.Near
