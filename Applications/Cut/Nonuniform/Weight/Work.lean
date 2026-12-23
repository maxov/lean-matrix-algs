import Applications.Cut.Nonuniform.Weight.Scale

/-! A fixed program for the exact rational weight. The arithmetic budget
depends on the logarithm of the numerator-denominator product. -/
namespace SC.WeightRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)

def program : Block :=
  .seq (.op (.load 12 0)) (.seq weight (.op (.store 0 23)))

def size (q : ℚ) := Nat.clog 2 (product q+1)

theorem limit_le (q : ℚ) : Denominator.limit q ≤ product q+1 := by
  have pos := q.den_pos
  have le : |q| ≤ (q.num.natAbs : ℚ) := by
    rw [← Denominator.num_eq]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast pos)
  have pn : q.num.natAbs ≤ product q := Nat.le_mul_of_pos_right _ pos
  apply max_le
  · exact Nat.ceil_le.mpr (le.trans (Nat.cast_le.mpr (by omega)))
  · by_cases h : q.num.natAbs = 0
    · have zero : q = 0 := by
        have hn : q.num = 0 := Int.natAbs_eq_zero.mp h
        exact q.num_div_den.symm.trans (by simp [hn])
      subst q
      simp [product]
    · exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)

theorem bound (q : ℚ) : 1+(cost q+1)+1 ≤ 44*(size q+1)^2 := by
  have le := Nat.clog_mono_right 2 (limit_le q)
  have sqrt := Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.sqrt_le_self (product q)))
  have den := (Denominator.bound q).trans
    (Nat.mul_le_mul_left 23 (Nat.pow_le_pow_left (Nat.succ_le_succ le) 2))
  unfold cost partCost IntegerSearch.sqrtCost size
  nlinarith

def entry : Rep Q 28 ℚ := fun _ q s => s.regs 0 = .inl 0 ∧ s.mem 0 = .inr q

theorem pc : program.size < 2^8 := by decide

theorem realizes :
    Realizes program entry (slice 0 Rational.scalar) scaleWeight
      (fun q => 1+(cost q+1)) (fun _ _ => True) := by
  rintro w q s ⟨zero,cell⟩
  have read := exec_read (dst := 12) zero cell (Nat.two_pow_pos w) rfl
  obtain ⟨a,run,y,fr⟩ := weight_spec (s := s.set 12 (.inr q)) (q := q) w rfl
  obtain ⟨d,write,out,_⟩ := storeScalar 0 23 w (scaleWeight q) a
    ⟨(fr.reg 0 (by decide)).trans zero,y⟩
  exact ⟨_,read.within.seq (run.seq write),out,trivial⟩

theorem work : UniformComputableInOLogWord Rational.scalar Rational.scalar scaleWeight size
    (fun b => (b+1)^2) := by
  apply realizes.work (by decide) pc (by decide : 0 < 44)
  · intro q w _ _
    rw [Rational.scalar,encField_encode]
    exact ⟨rfl,rfl⟩
  · exact bound

theorem execute (q : ℚ) {w : ℕ} (hw : 8 ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (Rational.scalar.encode q))
      (Rational.scalar.encode (scaleWeight q)) t ∧ t ≤ 1+(cost q+1)+1 := by
  rw [Rational.scalar,encField_encode]
  exact realizes.executesSlice (s := (State.initList (M := Q) (r := 28) (.inl 0) [.inr q]).data)
    (a := q) ⟨rfl,rfl⟩ (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

end SC.WeightRAM
