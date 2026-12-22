import Algorithms.Discrepancy.Rounding.Theory.Motion.Bounds

import Algorithms.Discrepancy.Gaussian.Determinant.Work
import Algorithms.Machine.IntegerSearch.Floor
import Algorithms.Machine.Algebraic.Scan
import Algorithms.Machine.Rational.Transfer
import Algorithms.Machine.Algebraic.Array

/-! Derive the step and the reciprocal mesh from k doublings in
the rational field. The only word-sized loop count is k itself. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}

variable {s t : X}

def twice : Prog :=
  .seq (.op (.alu .add 11 ![11,11])) (.op (.alu .wordAdd 10 ![10,8]))

def grow : Prog :=
  .seq (.op (.const 10 (.word 0))) <| .seq (.op (.const 11 (.rational 1)))
    (.loop (belowLength 10 9) twice)

def growTime (k : ℕ) := 1+(1+(k*(2+2)+2))

theorem grow_spec (idx : s.regs 9 = .inl k) (one : s.regs 8 = .inl 1) (fit : k < 2^w) :
    ∃ t, Exec w grow s t (growTime k) ∧ t.regs 11 = .inr ((2:ℚ)^k) := by
  let P (i : ℕ) (t : X) := t.regs 10 = .inl i ∧ t.regs 9 = .inl k ∧ t.regs 8 = .inl 1 ∧
    t.regs 11 = .inr ((2:ℚ)^i)
  let d := (s.set 10 (.inl 0)).set 11 (.inr 1)
  have start : P 0 d := ⟨rfl,idx,one,by rw [pow_zero]; rfl⟩
  have step (i : ℕ) (t : X) (g : P i t) (lt : i < k) : ∃ u, Exec w twice t u 2 ∧ P (i+1) u :=
    ⟨_,thenDo 1 (exec_add g.2.2.2 g.2.2.2)
      (exec_wordAdd (u := i) (v := 1) (by exact g.1) (by exact g.2.2.1) (by omega)),
      rfl,g.2.1,g.2.2.1,by rw [pow_succ,mul_two]; rfl⟩
  obtain ⟨t,run,out⟩ := scanExact 10 9 fit P (fun _ _ g => ⟨g.1,g.2.1⟩) start step
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).seq (exec_one.seq run),out.2.2.2⟩

def prepare : Prog :=
  .seq grow <| .seq (.op (.alu .mul 12 ![11,11])) <| .seq (.op (.alu .mul 12 ![12,11])) <|
  .seq (.op (.const 17 (.rational 1))) (.op (.alu .div 17 ![17,11]))

theorem prepare_spec (idx : s.regs 9 = .inl k) (one : s.regs 8 = .inl 1) (fit : k < 2^w) :
    ∃ t, Exec w prepare s t (growTime k+4) ∧ t.regs 12 = .inr (meshDenom k : ℚ) ∧
      t.regs 17 = .inr (dt k) ∧ Frame {10,11,12,17} ∅ s t := by
  obtain ⟨d,g,z⟩ := grow_spec idx one fit
  have eq : (meshDenom k:ℚ) = 2^k*2^k*2^k := by
    rw [meshDenom,Nat.cast_pow,Nat.cast_ofNat,show 3*k = k+k+k by omega,pow_add,pow_add]
  have aux : ∃ t, Exec w prepare s t (growTime k+4) ∧ t.regs 12 = .inr (meshDenom k : ℚ) ∧
      t.regs 17 = .inr (dt k) := by
    rw [eq]
    exact ⟨_,g.seq <| thenDo 3 (exec_mul z z) <|
      thenDo 2 (exec_mul (x := (2:ℚ)^k*2^k) (y := (2:ℚ)^k) rfl (by exact z)) <|
      thenDo 1 exec_one (exec_div (x := 1) (y := (2:ℚ)^k) rfl (by exact z) (by positivity)),rfl,rfl⟩
  obtain ⟨_,run,p,q⟩ := aux
  exact ⟨_,run,p,q,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Algorithm.Motion
