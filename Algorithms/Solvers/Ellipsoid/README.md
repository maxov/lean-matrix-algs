# Optimization using rational separation oracles

Open `MatrixAlgorithms.Ellipsoid`. Supply a function on rational centers.
Return `none` to accept and `some a` to cut. A [valid central cut](Theory/Basic.lean)
keeps all target points on the nonpositive side of the central hyperplane.
A zero normal can satisfy this contract only for an empty target.

## Guarantees

* [solve_sound](Theory/Run.lean) requires no geometric hypotheses.
  A successful result passed the oracle. [solve_complete](Theory/Complete.lean)
  requires positive dimension and a retained ball of radius ρ inside the
  initial radius R. For R ≤ 2ᵇρ the budget is 256d²(b+1) queries.
  Timeout excludes such a ball. It leaves emptiness undecided.
* [Weak optimization](Theory/Forward.lean) compares to centers whose entire
  closed ε-ball lies in the target. Its output can lie ε outside the target.
  See [Contracts](Theory/Contracts.lean) for the exact norms and allowances.
* [Reverse reduction](Theory/Reverse.lean) uses an optimizer at ε/6 to
  implement weak separation at ε. The proof uses a convex set inside a
  ball of radius R and 4(R+ε) ≤ 2ᵇε. No inner radius is required.
* [Strong optimization](Theory/Strong.lean) uses convexity, inner and outer
  radii and an exact oracle. The output belongs to the target and compares
  with every real competitor. A bound on objective spread can improve the
  iteration budget.

## Arithmetic

The [grid](Theory/Grid.lean) approximates the normalized cut in coordinates
of the current ellipsoid. Clearing its fixed denominator once per step
gives a [common denominator](Theory/Size.lean) for the center and factor.
No rounding of the factor is necessary. For any nonzero cut with a
positive-determinant factor, the [rounded normal](Theory/Grid.lean) has
squared length at least 63/64. The [update](Theory/Step.lean) decreases
the log determinant by at least 3/(1024d).

The [determinant bound](Theory/Interior.lean) is sharp. If the ellipsoid
with positive-determinant factor F contains a ball of radius ρ, every unit
vector w has a preimage of ρw under F of norm at most one. Take half the
difference of preimages of opposite points in the ball to cancel the center.
Repeating this argument on each axis yields a matrix U with column norms
at most one and FᵏU = ρᵏI. Thus (ρᵈ / det F)ᵏ ≤ d! for every k, forcing
det F ≥ ρᵈ. These preimages only enter the proof. The solver uses fewer
iterations without any additional matrix operations.

[Binary execution](Binary/Solve.lean) takes a single polynomial-time oracle
transducer across dimensions. It handles arbitrary lists and agrees with
the mathematical oracle on dimension-correct inputs. Time and space cover
the query, result, iteration and final output. Dimensions and the exponent b
are unary. The radius and vector entries are reduced binary rationals.
See the [binary regressions](../../../Tests/Bits/Ellipsoid.lean).

The [GLS treatment of oracle reductions](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/ellipsoid-lovasz.pdf)
motivates the interfaces. The grid, constants and determinant proof are
specific to this implementation.

## How to select an oracle

[Weak](Theory/Weak.lean) takes an outer bound and positive ε. Separation
at ε/4 gives optimization at ε, with additive error measured on the
original objective. Optimization at ε/6 gives separation at ε for convex
sets of positive dimension or nonempty sets in dimension zero. Here
dimension means the number of ambient coordinates. An empty target in
dimension zero admits no unit normal. These reductions use a closed
ball for erosion and an actual nearby point for acceptance.

For exact acceptance, [maximize](Theory/Maximize.lean) takes an inner
radius, outer radius and additive tolerance. The center of the inner
ball can be unknown. The [implicit example](../../../Applications/SDP/Theory/Uncertainty.lean)
derives these bounds from a rectangular matrix.
