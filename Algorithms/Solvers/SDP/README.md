# Rational semidefinite programming

For a first example, [optimize a correlation](../../../Examples/SDP.lean)
and certify an upper bound on every feasible real competitor.

Use `MatrixAlgorithms.SDP`. [Pencil](Theory/Pencil.lean) represents
A₀ + ∑ xᵢ Aᵢ with symmetric rational data. A [System](Theory/Separation.lean)
is a list of pencils with a common variable dimension and independent block
orders. [Form.ge](Theory/Form.lean) turns a nonnegative affine expression
into a scalar constraint. A rejected block supplies a negative quadratic
form and therefore a cut valid for every real feasible point.

[System.find](Theory/Find.lean) searches from coordinate bound B and margin r.
Completeness needs a real witness in the box with each block at least rI,
for r positive. The algorithm computes a radius using the sum of the
absolute entries of the coefficient matrices. This is a sufficient
conditioning hypothesis. A feasible problem can fail it.

## Bounded certificates

For a minimization problem on a box, [Certificate](Theory/Certificate.lean)
records x, slack t ≥ 0, a PSD multiplier Y of trace at most S, and an
additive gap. The lower bound minimizes the Lagrangian over the box and
charges the absolute stationarity residuals. A large enough S ensures
either t ≤ δ or a proof that the original constraints have no solution
in the specified box. A shift by δI bounds a matrix violation. It gives
no general distance bound to the feasible set.

The [compact game](Theory/Game.lean) has a real saddle point even for an
infeasible original pencil. The [joint constraints](Theory/Joint.lean)
encode its penalized gap. [Repair](Theory/Repair.lean) uses a supplied
strict rational point to obtain an exactly feasible rational vector.
A general rational SDP need not have a rational feasible point. For
example the PSD blocks with rows (2,x), (x,1) and (x,1), (1,x/2)
together force x = √2.

See [de Klerk and Vallentin](https://arxiv.org/pdf/1507.03549#page=2)
for a related bounded-interior guarantee. The [binary encoding](Binary/Encoding.lean)
stores the dimension and explicit coefficient tables. [Tests](../../../Tests/Bits/SDPOracle.lean)
include empty blocks, a singular boundary and early rejection.

## Choosing the guarantee

* [Pencil.bounded](Theory/Solve.lean) minimizes a linear objective over a
  pencil in a box of radius R > 0. Supply positive tolerances ε for the
  objective and δ for the matrix shift. The output includes the primal
  vector, nonnegative shift and PSD multiplier. [Binary.minimize_polyTime](Binary/Solve.lean)
  covers a uniform binary transducer from explicit tables through output.
  The result is an existence proof of polynomial bounds. It does not give
  a practical runtime estimate.
* [Pencil.exactPoint](Theory/Solve.lean) requires a rational point with
  shift margin σ > 0 inside the box. It achieves true feasibility and an
  additive dual gap of at most ε.
* [Equations.maximize](Theory/Relative.lean) accepts multiple blocks,
  equality constraints and an inner ball within those equations. The
  caller needs the radii only. The [binary proof](Binary/Relative.lean)
  includes [Bareiss elimination](../../Matrix/Rational/Theory/Equations.lean)
  and a bound on the expansion of the parameterization.
  See the [graph clients](../../../Applications/SDP/README.md).
* [Equations.bounded](Theory/Bounded.lean) handles an arbitrary list of
  blocks and affine equations in a box of radius R ≥ 0. For positive ε
  and δ, the answer either proves infeasibility within the box or gives an
  exact solution of the equations with a common slack t in [0, δ]. The
  box can expand to R + t and each PSD block can shift by tI. Compare the
  objective against all exact feasible points in the original box. At
  R = 0 the algorithm checks the origin exactly.

[Check](Theory/Check.lean) verifies independently proposed gap and
infeasibility witnesses for a pencil. For the affine solver use
[inspect](Binary/Inspect.lean) with the same encoded task as the
solver. [Tests](../../../Tests/Bits/SDPBounded.lean) exercise both valid
and invalid witnesses.

## Interpreting a result

A small slack is compatible with infeasibility of the original constraints.
The objective comparison is one-sided. An infeasible candidate can improve
on the optimum. The verifier checks the proposed vector and multiplier at
the declared dimensions, filling missing entries with zero and ignoring
excess entries. It certifies that decoded proposal only.

For exact optimization the inner ball in [Relative](Theory/Relative.lean)
is measured **inside the supplied equations**, in the Euclidean norm of
the original variables. An additional equality implicit in the PSD blocks
can make this radius zero. The outer ball is centered at zero. An unknown
center of the inner ball suffices. The rational radius bounds and tolerance
are encoded inputs.

[De Klerk and Vallentin, Theorem 1.1](https://arxiv.org/pdf/1507.03549#page=2)
use a supplied feasible matrix and Frobenius radii. When applying this
library, interpret a relative ball as feasible points of the form X₀ + H
where H solves the homogeneous equations and has norm at most r. Count
the center only once. The Lean statement uses a difference from the
center directly. It does not require strict positivity of a matrix that
is singular throughout that affine space.
