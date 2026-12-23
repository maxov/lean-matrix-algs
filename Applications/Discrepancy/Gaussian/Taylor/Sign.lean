import Applications.Discrepancy.Gaussian.Taylor.Sum

/-! Accumulate the sign decisions as one bit. A nonzero imaginary
part fails even when the real part is positive. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def sign : Prog :=
  .branch (.test .lt ![10,12]) (.op (.const 40 (.word 0)))
    (.branch (.test .eq ![11,12]) .skip (.op (.const 40 (.word 0))))

theorem sign_spec {b : Bool} {z : G} (w : ℕ) (h : Pair s 10 11 z)
    (zero : s.regs 12 = .inr 0) (flag : s.regs 40 = .inl b.toNat) :
    ∃ t, ExecWithin w sign s t 5 ∧ t.regs 40 = .inl (b && nonnegative z).toNat := by
  have lt := lt_eval w h.1 zero
  have eq : (Cond.test (M := Q) .eq ![11,12]).eval w s = some (decide (z.2 = 0)) := by
    simp [Cond.eval,evalTest,admissible,Fin.forall_fin_two,h.2,zero]
  have set := exec_word (s := s) (dst := 40) (Nat.two_pow_pos w)
  by_cases neg : z.1 < 0
  · have e : Exec w sign s (s.set 40 (.inl 0)) 2 :=
      .branch_pos (n := 1) (lt.trans (by simp [neg])) set
    exact ⟨_,e.within.mono (by decide),by simp [nonnegative,neg.not_ge,Data.set]⟩
  have ok := le_of_not_gt neg
  by_cases real : z.2 = 0
  · have e : Exec w sign s s 3 := .branch_neg (n := 1)
      (lt.trans (by simp [neg])) (.branch_pos (n := 0) (eq.trans (by simp [real])) .skip)
    exact ⟨_,e.within.mono (by decide),by simp [nonnegative,real,ok,flag]⟩
  exact ⟨_,.branch_neg (lt.trans (by simp [neg]))
    (.branch_neg (eq.trans (by simp [real])) set.within),
    by simp [nonnegative,real,Data.set]⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
