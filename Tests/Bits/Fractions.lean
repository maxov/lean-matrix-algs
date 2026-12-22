import Algorithms.Foundations.Arithmetic.Fraction

open BitComplexity

example {x y : Fraction} {b c : ℕ} (hx : x.Fits b) (hy : y.Fits c) :
    (x.div y).Fits (b+c) ∧ (x.div y).value = x.value / y.value :=
  ⟨hx.div_bound hy, x.value_div y⟩
