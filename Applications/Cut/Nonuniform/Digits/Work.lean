import Applications.Cut.Nonuniform.Digits.Start
import Applications.Cut.Nonuniform.Weight.Work

/-! Emit the ordinary length-prefixed coefficient vector. The word
width depends on the bit length of the product, never the product itself. -/
namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.WeightRAM (size product)

variable {w p a k i : ℕ} {s b t : Scores.State} {z q : ℚ}

theorem depth_le (q : ℚ) : depth q ≤ size q+1 :=
  Nat.succ_le_succ ((Nat.log_anti_left (by decide : 1 < 2) (by decide : 2 ≤ 4)).trans
    ((Nat.log_le_clog _ _).trans (Nat.clog_mono_right _ (Nat.le_succ _))))

theorem values_length (q : ℚ) : (values q).length ≤ 3*(size q+1) := by
  rw [values_eq]
  exact (length _ _ _ (Nat.lt_pow_succ_log_self (by decide) _)).trans
    (Nat.mul_le_mul_left _ (depth_le q))

def program : Block :=
  .seq (.op (.load 12 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.copy 13 1)) <| .seq digits <|
  .seq (.op (.alu .wordSub 13 ![13,1])) (.op (.store 0 13))

def budget (q : ℚ) := 1+(1+(1+(cost q+2)))

theorem bound (q : ℚ) : budget q+1 ≤ 90*(size q+1)^2 := by
  have le := Nat.clog_mono_right 2 (WeightRAM.limit_le q)
  have den := (Denominator.bound q).trans
    (Nat.mul_le_mul_left 23 (Nat.pow_le_pow_left (Nat.succ_le_succ le) 2))
  have h : Nat.clog 2 (product q) ≤ size q := Nat.clog_mono_right _ (Nat.le_succ _)
  have mul := Nat.mul_le_mul (depth_le q)
    (show bodyCost (product q)+2 ≤ 11*size q+36 by unfold bodyCost MeshRAM.round; omega)
  unfold budget cost WeightRAM.partCost
  change Denominator.cost q ≤ 23*(size q+1)^2 at den
  nlinarith

def entry : Rep Q 28 ℚ := fun w q s =>
  s.regs 0 = .inl 0 ∧ s.mem 0 = .inr q ∧ 1+(values q).length < 2^w

theorem pc : program.size < 2^8 := by decide

theorem realizes :
    Realizes program entry (slice 0 Rational.vector) values budget (fun _ _ => True) := by
  rintro w q s ⟨base,cell,fit⟩
  have one : 1 < 2^w := by omega
  have read := exec_read (dst := 12) base cell (Nat.two_pow_pos w) rfl
  let a := ((s.set 12 (.inr q)).set 1 (.inl 1)).set 13 (.inl 1)
  obtain ⟨b,run,out⟩ := digits_spec (s := a) (q := q) rfl rfl rfl fit
  have z := (Frame.saved run 0 (by decide)).trans base
  have inc : b.regs 1 = .inl 1 := Frame.saved run 1 (by decide)
  have sub := exec_wordSub (dst := 13) out.ptr inc fit (by omega)
  let c := b.set 13 (.inl (1+(values q).length-1))
  have len : c.regs 13 = .inl (values q).length := by simp [c,Data.set]
  have put := Exec.store (k := w) (x := c) (addr := 0) (src := 13) (a := 0)
    (by simp [address,show c.regs 0 = .inl 0 from z])
    (by simp [admissible,len,show (values q).length < 2^w by omega])
  refine ⟨_,read.within.seq ((exec_word one).within.seq ((exec_copy (n := 1) rfl one).within.seq
    (run.seq (sub.seq put).within))),?_,trivial⟩
  have room : 0+(Eliminate.squareVector q).1 < 2^w := by
    simp only [values,List.length_ofFn] at fit
    omega
  refine vectorResult (by exact z) room ?_ ?_
  · simp [Data.write,len,values]
  · intro i
    have e := out.cell i.val (by simp [values])
    simpa [Data.write,c,Data.set,values,show 1+i.val ≠ 0 by omega] using e

theorem work : UniformComputableInOLogWord Rational.scalar Rational.vector values size
    (fun b => (b+1)^2) := by
  apply realizes.work (by decide) pc (by decide : 0 < 90)
  · intro q w hw _
    rw [Rational.scalar,encField_encode]
    have h := (MatrixAlgorithms.space_of_width (N := size q) hw).2
    exact ⟨rfl,rfl,by have := values_length q; omega⟩
  · exact bound

theorem execute (q : ℚ) (hw : 8 ≤ w) (fit : 1+(values q).length < 2^w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (Rational.scalar.encode q))
      (Rational.vector.encode (values q)) t ∧ t ≤ budget q+1 := by
  rw [Rational.scalar,encField_encode]
  exact realizes.executesSlice (s := (State.initList (M := Q) (r := 28) (.inl 0) [.inr q]).data)
    (a := q) ⟨rfl,rfl,fit⟩ (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

end SC.Digits
