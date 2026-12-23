import Computation.Parameters
import Computation.Parameters.Cache.Online

/-! Compile a sequence whose length and instruction operands both vary.
This includes n = 0 and n = 1, when the body must be skipped. -/
noncomputable section
namespace RAMLib.Checks
open Parameters Online

private def input : Parameters.Context ℕ 1 := ⟨id, fun n _ => n⟩
private def body (_ i : ℕ) : Flat.Block 1 := .cpu (.op (.const 0 (.word i)))

example : Uniform input (fun n => Flat.Block.sequence (body n) 1 n.log2) := by
  have num : Parameters.Word input id := Word.arg 0 Growth.Polynomial.input
  exact Uniform.sequence body 1 num.log2 num.poly.log
    (.cpu (.word 0 ((Word.const 1).add num.log2.index)))

/-- A loop containing input-dependent word and field literals. The
fixed initializer charges each once even when the loop runs n times. -/
private def sample (n : ℕ) : Flat.Block 5 :=
  .seq (.cpu (.op (.const 0 (.word n)))) <|
  .seq (.cpu (.op (.const 1 (.word 0)))) <|
  .loop (Algebraic.belowLength 1 0) <|
  .seq (.draw 2) <| .seq (.cpu (.op (.const 3 (.word (n+1))))) <|
  .seq (.branch (Algebraic.belowLength 2 3) (.cpu (.op (.const 4 (.rational (1/((n+1:ℕ):ℚ))))))
    (.cpu (.op (.const 4 (.rational 0))))) <|
  .seq (.cpu (.op (.const 2 (.word 1)))) (.cpu (.op (.alu .wordAdd 1 ![1,2])))

example :
    ∃ m k : ℕ, ∃ c : Flat.Block (5+1+m+k+1), ∀ n (s : Source),
      max (width n k) (c.size.log2+1) ≤ s.width →
      c.size < 2^s.width ∧ Flat.Sim s (Linked input n (by omega)) (sample n) c 1
        (m*time n k) := by
  have num : Parameters.Word input id := Word.arg 0 Growth.Polynomial.input
  have next := num.add (.const 1)
  have h : Cached input sample :=
    .seq (.cpu (.word 0 num)) <| .seq (.fixed _) <| .loop _ <|
    .seq (.draw 2) <| .seq (.cpu (.word 3 next)) <|
    .seq (.branch _ (.cpu (.rational 4 ((Field.const 1).div next.cast))) (.fixed _)) (.fixed _)
  exact h.costed

end RAMLib.Checks
