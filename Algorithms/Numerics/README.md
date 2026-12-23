# Numerical algorithms

Use `lake build Numerics`. These algorithms have mathematical error or
reduction guarantees beyond the field operations supplied by
[Computation](../../Computation/README.md).

* [Approximation](Approximation/) implements dyadic estimates. Start with
  [square root](Approximation/Root.lean) or the [CDF](Approximation/CDF.lean)
  and follow the [pure bounds](../../Foundations/Approximation/) separately.
* [Denominator](Denominator/) computes the reduced denominator of a rational.
  [Work](Denominator/Work.lean) connects its implementation to the encoded
  answer and word-width and time guarantees.
