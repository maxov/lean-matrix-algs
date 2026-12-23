import Applications.Cut.Uniform.Trials.Decoder.Mesh

/-! Prepare a contiguous batch for the fixed-register inverse sampler. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Random.Inverse
open RAMLib.Approximation
variable {n m r w p len : ℕ} {kind : Bool}

theorem terms_bound (hr : 0 < r) : (grid n m r kind).terms ≤ (128*r)^2 := by
  have u : radius r ≤ 67*r := by unfold radius width; omega
  have le := Nat.pow_le_pow_left u 2
  have sq : r ≤ r^2 := Nat.le_self_pow (by decide) r
  rw [mul_pow] at le ⊢
  cases kind <;> simp only [grid,terms,Bool.false_eq_true,↓reduceIte]
  · unfold radius width at *
    omega
  omega

theorem fits (hr : 0 < r) (wide : 2^width r < 2^w) :
    (grid n m r kind).Fits w := by
  have size : 2*2^(54*r+3) < 2^w := by
    rw [mul_comm,← pow_succ]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by unfold width; omega)) wide
  refine ⟨size,?_,(Nat.lt_two_pow_self (n := 54*r+3)).trans (by omega)⟩
  apply lt_of_le_of_lt (terms_bound hr)
  have a : 128*r ≤ 2^(7+r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  refine (Nat.pow_le_pow_left a 2).trans_lt ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by unfold width; omega)).trans_lt wide

abbrev Block := Cslib.GenericRAM.Code real 38

def setup (n m r p len : ℕ) (kind : Bool) : Block :=
  .seq (Registers.rename bank (compute n m r)) <|
  .seq (.op (.const 1 (.word (grid n m r kind).terms))) <|
  .seq (.op (.const 24 (.word (54*r+3)))) <|
  .seq (natural 27 (radius r)) <| .seq (natural 28 (2^(54*r+1))) <|
  .seq (natural 31 (2^width r)) <|
  .seq (.op (.const 32 (.word p))) <| .seq (.op (.const 34 (.word len))) <|
  .seq (.op (.const 35 (.word 1))) (.op (.const 37 (.word (2^(54*r+3)))))

def setupTime := 10+spacing.cost 0+1+12

theorem setup_spec (s : Data real 38) (hr : 0 < r) (fn : n < 2^w) (fm : m < 2^w)
    (wide : 2^width r < 2^w) (endFit : p+len < 2^w) :
    ∃ t, Exec w (setup n m r p len kind) s t setupTime ∧
      Ready (grid n m r kind) (2^width r) p len t ∧ t.mem = s.mem := by
  have f := fits (kind := kind) (n := n) (m := m) hr wide
  have cap : 2^(54*r+3) < 2^w := by
    exact (Nat.pow_le_pow_right (by decide) (by unfold width; omega)).trans_lt wide
  have ft : 2^(7*r+3) < 2^w := (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt cap
  have off : 2^(54*r+1) < 2^w := (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt cap
  have rad : radius r < 2^w := by
    have := Nat.lt_two_pow_self (n := 7*r+3)
    have : radius r ≤ 128*r := by unfold radius width; omega
    have : 128*r ≤ 2^(7*r+3) := by
      apply le_trans (b := 2^(7+r))
      · rw [pow_add]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨u,h,val,mem⟩ := compute_spec (Registers.view bank s) fn fm ft
  obtain ⟨t,ex,eq,_⟩ := Registers.invoke (x := s) (by decide : 32 ≤ 38) h
  have meshVal : t.regs 29 = .inr (step n m r) := (congrArg (fun z => z.regs 29) eq).trans val
  refine ⟨_,thenDo 12 ex <| thenDo 11 (exec_word f.terms) <| thenDo 10 (exec_word f.steps) <|
    thenDo 8 (exec_natural rad) <| thenDo 6 (exec_natural off) <| thenDo 4 (exec_natural wide) <|
    thenDo 3 (exec_word (show p < 2^w by omega)) <|
    thenDo 2 (exec_word (show len < 2^w by omega)) <|
    thenDo 1 (exec_word (show 1 < 2^w by have := f.two; omega)) (exec_word cap),
    ⟨⟨rfl,rfl,rfl,?_,meshVal,rfl⟩,rfl,rfl,rfl,rfl⟩,(congrArg Data.mem eq).trans mem⟩
  change Sum.inr (α := ℕ) (↑(2^(54*r+1):ℕ):ℝ) = .inr ((offset r:ℤ):ℝ)
  simp [offset]

end UniformCut.Grid.Coordinates.Decoder
