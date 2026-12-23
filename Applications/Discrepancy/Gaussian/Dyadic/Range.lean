import Applications.Discrepancy.Gaussian.Dyadic.Height

/-! Double the unit in the field until it reaches the recovered
threshold. The result is the upper radius 2^H, without converting H
or its power of two into an address. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def double : Prog :=
  .seq (.op (.const 1 (.rational 1))) <| .seq (.op (.const 2 (.rational 2))) <|
  .seq (.op (.const 3 (.rational 0))) <| .seq (.op (.const 4 (.rational 1))) <|
  .seq (.op (.const 5 (.rational 1))) (IntegerSearch.grow slots false)

def doubleCost (H : ℕ) := 5+(4*H+2)

theorem double_spec (w : ℕ) (target : s.regs 0 = .inr (m:ℚ)) :
    ∃ t, Exec w double s t (doubleCost (Nat.clog 2 m)) ∧
      t.regs 4 = .inr ((2:ℚ)^Nat.clog 2 m) := by
  let a := ((((s.set 1 (.inr 1)).set 2 (.inr 2)).set 3 (.inr 0)).set 4 (.inr 1)).set 5 (.inr 1)
  have cut : IntegerSearch.Cutoff false (m:ℚ) m := by intro j; simp [IntegerSearch.value]
  have level : IntegerSearch.Level slots false (m:ℚ) 0 a := by
    refine ⟨⟨target,rfl,rfl⟩,rfl,?_,?_⟩
    · rw [pow_zero,Nat.cast_one]; rfl
    · simp only [IntegerSearch.value,pow_zero,Nat.cast_one,Bool.false_eq_true,ite_false,mul_one]
      rfl
  obtain ⟨t,run,out⟩ := IntegerSearch.grow_spec w cut level
  have e := out.power
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  rw [doubleCost,show 5 = 1+(1+(1+(1+1))) by decide]
  simp only [Nat.add_assoc]
  exact ⟨_,exec_one.seq <| (Rational.exec_literal w 2).seq <| exec_zero.seq <|
    exec_one.seq (exec_one.seq run),e⟩

def radius : Prog := .seq readTrace (.seq measure double)
def rangeCost (H : ℕ) := 7+(1+(23*(H+1)^2+(1+(1+(3+2))))+doubleCost H)

theorem radius_spec (h : Cache s w p q A) :
    ∃ t, ExecWithin w radius s t (rangeCost (searchHeight A)) ∧
      t.regs 4 = .inr ((2:ℚ)^searchHeight A) ∧ Cache t w p q A := by
  obtain ⟨a,read,val,dim,_⟩ := readTrace_spec h
  obtain ⟨b,num,x⟩ := measure_spec w val dim
  obtain ⟨t,run,out⟩ := double_spec w x
  have bound := (Denominator.bound (realTrace A)).trans
    (Nat.mul_le_mul_left 23 (Nat.pow_le_pow_left (Nat.add_le_add_right (limit_le A) 1) 2))
  have go : ExecWithin w radius s t (rangeCost (searchHeight A)) := by
    refine read.seq ((num.mono ?_).seq run.within)
    omega
  exact ⟨_,go,out,h.keep (Frame.scratch go {i : Fin 48 | i < 32} (by decide)) (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
