import Applications.Cut.Nonuniform.Radius.Loop

/-! The input is an ordinary square table. Return the exact order of
radii paired with the second block of bits by SC.unpack. -/
namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n i j p w r : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {lo z q : ℚ}

def header : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.load 2 2)) <| .seq (.op (.const 4 (.word 3))) <|
  .seq (.op (.alu .wordAdd 13 ![4,2])) (.op (.alu .wordAdd 5 ![13,1]))

def program : Block := .seq header (.seq enumerate (.op (.store 13 12)))

def answer (a : Square ℚ) := List.ofFn (atRank a.A)
def budget (a : Square ℚ) := 6+(cost a.n (rationalScales a.A).card+1)
def size (a : Square ℚ) := a.n*a.n

def entry : Rep Q 28 (Square ℚ) := fun w a s =>
  OutputsSlice s.mem 0 ((squareEnc ℚ).encode a) ∧ 4+2*(a.n*a.n) < 2^w

theorem realizes : Realizes program entry (slice 13 Rational.vector) answer budget
    (fun _ _ => True) := by
  rintro w a s ⟨cells,room⟩
  change OutputsSlice s.mem 0 (.inl a.n :: .inl a.n ::
    Rational.vector.encode (List.ofFn (flat a.A))) at cells
  rw [outputsSlice_cons,outputsSlice_cons,vectorSlice] at cells
  have start : ∃ b, Exec w header s b 6 ∧ b.regs 1 = .inl 1 ∧ b.regs 2 = .inl (a.n*a.n) ∧
      b.regs 4 = .inl 3 ∧ b.regs 5 = .inl (3+a.n*a.n+1) ∧ b.regs 13 = .inl (3+a.n*a.n) ∧
      ArrayAt b w 3 (flat a.A) := by
    exact ⟨_,thenDo 5 (exec_word (by omega : 1 < 2^w)) <| thenDo 4 (exec_word (by omega : 2 < 2^w)) <|
      thenDo 3 (exec_read (a := 2) (v := .inl (a.n*a.n)) rfl cells.2.2.1 (by omega)
        (decide_eq_true (by omega : a.n*a.n < 2^w))) <|
      thenDo 2 (exec_word (by omega : 3 < 2^w)) <|
      thenDo 1 (exec_wordAdd (u := 3) (v := a.n*a.n) rfl rfl (by omega))
        (exec_wordAdd (u := 3+a.n*a.n) (v := 1) rfl rfl (by omega)),
      rfl,rfl,rfl,rfl,rfl,by omega,cells.2.2.2⟩
  obtain ⟨b,head,one,len,src,dst,ptr,data⟩ := start
  have n := card_le a.A
  obtain ⟨c,run,out⟩ := enumerate_spec (d := a.A) one len src dst data (by omega) (by omega)
  have p := (Frame.saved run 13 (by decide)).trans ptr
  have write := Exec.store (k := w) (x := c) (addr := 13) (src := 12) (a := 3+a.n*a.n)
    (by simp [address,p,show 3+a.n*a.n < 2^w by omega])
    (by simp [admissible,out.count,show (rationalScales a.A).card < 2^w by omega])
  refine ⟨_,head.within.seq (run.seq write.within),vectorResult p (by omega) ?_ ?_,trivial⟩
  · simp [Data.write,out.count]
  · intro u
    exact (Function.update_of_ne (show 3+a.n*a.n+1+u.val ≠ 3+a.n*a.n by omega) _ _).trans
      (out.sent u u.isLt)

theorem time (a : Square ℚ) :
    budget a+1 = 19+12*a.n^2+(rationalScales a.A).card*(12*a.n^2+10) := by
  unfold budget cost rate searchCost
  ring

theorem pc : program.size < 2^8 := by decide

theorem work : UniformComputableInOLogWord (squareEnc ℚ) Rational.vector answer size
    (fun u => (u+1)^2) := by
  apply realizes.work (by decide) pc (by decide : 0 < 19)
  · intro a w hw _
    have := (MatrixAlgorithms.space_of_width (N := a.n*a.n) hw).2
    exact ⟨State.outputsSlice_initList _ _ rfl,by omega⟩
  · intro a
    rw [time,size,sq]
    have := Nat.mul_le_mul_right (12*(a.n*a.n)+10) (card_le a.A)
    nlinarith

theorem execute (a : Square ℚ) (hw : 8 ≤ w) (fit : 4+2*(a.n*a.n) < 2^w) :
    ∃ t, ExecutesSlice w (program.program 13) (.initList (.inl 0) ((squareEnc ℚ).encode a))
      (Rational.vector.encode (answer a)) t ∧ t ≤ budget a+1 :=
  realizes.executesSlice (a := a) (s := (State.initList (M := Q) (.inl 0)
    ((squareEnc ℚ).encode a)).data) ⟨State.outputsSlice_initList _ _ rfl,fit⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

end SC.Radii
