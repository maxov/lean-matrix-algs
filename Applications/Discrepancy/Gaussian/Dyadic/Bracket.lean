import Applications.Discrepancy.Gaussian.Dyadic.Point

/-! The running lower endpoint and the interval length are field
elements. A second, fixed length detects the final interval. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

structure Ready (s : X) (w p q : ℕ) (A : Table n) (H j k : ℕ) : Prop where
  data : Cache s w p q A
  width : s.regs 42 = .inr (gap H k)
  low : s.regs 43 = .inr (point H j)
  unitLen : s.regs 44 = .inr (gap H 0)
  two : s.regs 45 = .inr 2

def setup : Prog :=
  .seq (.op (.copy 42 4)) <| .seq (.op (.const 43 (.rational 0))) <|
  .seq (.op (.const 44 (.rational 1))) <| .seq (.op (.const 45 (.rational 128))) <|
  .seq (.op (.alu .mul 45 ![45,42])) <| .seq (.op (.alu .div 44 ![44,45]))
    (.op (.const 45 (.rational 2)))

theorem setup_spec (h : Cache s w p q A) (cap : s.regs 4 = .inr ((2:ℚ)^H)) :
    ∃ t, Exec w setup s t 7 ∧ Ready t w p q A H 0 (calls H) := by
  let t := ((((((s.set 42 (.inr ((2:ℚ)^H))).set 43 (.inr 0)).set 44 (.inr 1)).set 45
    (.inr 128)).set 45 (.inr (128*2^H))).set 44 (.inr (1/(128*2^H)))).set 45 (.inr 2)
  have go : Exec w setup s t 7 :=
    thenDo 6 (move cap) <| thenDo 5 exec_zero <| thenDo 4 exec_one <|
    thenDo 3 (Rational.exec_literal w 128) <|
    thenDo 2 (exec_mul (x := 128) (y := (2:ℚ)^H) rfl rfl) <|
    thenDo 1 (exec_div (x := 1) (y := (128:ℚ)*2^H) rfl rfl (by positivity))
      (Rational.exec_literal w 2)
  exact ⟨_,go,h.keep (Frame.scratch go.within {42,43,44,45} (by decide)) (by decide),
    by rw [gap_full]; rfl,by simp [t,Data.set,point],by rw [gap_end]; rfl,rfl⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
