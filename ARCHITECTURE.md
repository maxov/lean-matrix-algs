# Proposal for composable matrix and graph algorithms in Lean

**First milestone — prove one preconditioned iterative solver, then change how the matrix and preconditioner are stored without rewriting the solver.** An algorithm author should be able to organize a proof around the same lemmas, primitive calls and running-time estimates as in a paper.

This proposal builds on the [current machine and trust boundary](DESIGN.md). Keep the structured Real RAM as the first implementation. Move word-size verification and compilation to a separate project milestone. The main design question is whether clients can combine independently verified algorithms and retain useful complexity bounds.

## Architecture

```mermaid
flowchart TD
    Spec["Mathematical specifications"] --> API["Operator, preconditioner and solver contracts"]
    API --> Algo["Generic algorithms and complexity proofs"]
    Algo --> Lang["Verified program combinators over finite commands"]
    Lang --> Real["Structured exact Real RAM"]
    Lang --> Tape["Execution with a random tape"]
    Lang --> Rat["Exact rational execution"]
    Lang --> Approx["Finite-precision execution"]
    Real --> Compile["Word bounds and verified compilation"]
    Rat --> Bits["Encoding, arithmetic and bit costs"]
    Approx --> Bits
```

The arrows show how a proof progresses from a mathematical goal to an implementation. Randomness can accompany any arithmetic model. A fixed tape determines an execution, and a distribution on tapes gives a separate probability theorem.

| Proof | What the author proves | What can change independently |
|---|---|---|
| Mathematical | One step contracts an error measure, so iteration reaches the desired accuracy. | Representation, memory, cost model |
| Algorithmic | One fixed program implements the recurrence using verified calls, with a symbolic budget. | Dense, sparse or implicit implementations |
| Implementation | Particular commands realize each call, meet its budget and preserve live data. | The kernel, its layout and its constants |

Changing a primitive requires rechecking its contract and substituting the new cost. A change to its mathematical guarantee, such as replacing an exact solve with an approximate one, also requires checking the client's hypotheses.

## 1. Make interfaces the unit of reuse

[`Problem` and `Service`](RealRAM/Interfaces.lean) already separate the mathematical request from setup and query code. Extend them with small, specialized contracts. Start with applying a linear operator, applying a correction to a valid residual and solving a system to a requested accuracy.

The two Lean blocks in this document form one example when concatenated. This first definition lets a client ask for `A x` without choosing a matrix layout.

```lean
import RealRAM.Interfaces
import RealRAM.Refinement
import RealRAM.SparseSolve

open RealRAM
namespace Proposal

structure OperatorFamily where
  Data : Type
  dim : Data → ℕ
  admissible : Data → Prop
  action : ∀ d, Vec (dim d) →ₗ[ℝ] Vec (dim d)

def OperatorFamily.problem (A : OperatorFamily) : Problem where
  Data := A.Data
  Query d := Vec (A.dim d)
  Output d := Vec (A.dim d)
  admissible := A.admissible
  valid _ _ := True
  correct d x y := y = A.action d x
```

An implementation supplies a `Service A.problem`. Its `build` and `query` are finite commands fixed before the data, dimension and vector are quantified. The mathematical action specifies the output. Only the commands can produce it at runtime.

For example, a caller may know only that its operator is a linear map $L$. Each implementation proves that its stored data denote $L$. If a dense array and a coordinate list denote the same $L$, the caller can reuse the same correctness lemma. Constructing one representation from the other is a separate algorithm with its own cost.

For a square operator of dimension $n$, target the following query bounds after setup.

| Implementation | Cost per application | Existing proof to adapt |
|---|---|---|
| Dense row-major matrix | $O(n^2+1)$ | [`Dense.mulVec_spec`](RealRAM/Dense.lean) |
| Coordinate list with $z$ stored entries, including duplicates | $O(n+z+1)$ | [`COO.mul_spec`](RealRAM/Sparse.lean) |
| Graph Laplacian with $m$ stored edges | $O(n+m+1)$ | [`Graph.lap_spec`](RealRAM/Graph.lean) |
| Factor correction with $q$ edits | $O(n+q+1)$ | [`SparseFactor.correction_spec`](RealRAM/FactorPass.lean) |
| Composition $AB$ | $T_B(x)+T_A(Bx)+T_{\rm transfer}$ | New composition rule, applying $B$ first |

Use a separate correction contract for preconditioners. Some only accept residuals in the range of $A$. The iteration theorem needs a valid call and a contraction guarantee. Requiring a linear correction on every vector would exclude the existing [`Solver` contract](RealRAM/Refinement.lean).

### Make simultaneous use safe

`Service.run` preserves its own prepared state. The solver needs the operator, the preconditioner, the right-hand side and the current iterate to coexist. Add a compatibility proof for each composition.

- Show that every admissible input has a joint memory representation. Preserve the existing requirement that the output layout determines a unique result.
- Extend [`Frame`](RealRAM/Kernels.lean) to describe permitted writes to several banks or ranges. Check setup and query writes against every value still in use. Scratch may contain arbitrary data on entry.
- Allow an in-place result when the overwritten input has had its last use. Charge for packing, copying or changing representation whenever the layouts differ. A view is free when the memory already represents the requested value.
- Charge setup once when the prepared data survive. Charge each new request, including the work to put it in the required layout.

A useful test is [`COO.Stored`](RealRAM/Sparse.lean). It uses natural header cell 2 for the entry count. Both existing solver loops read their iteration parameter from the same cell. Pass the loop-count address as a fixed syntax parameter and use a different header for the COO solver. Test with unequal entry and iteration counts so accidental aliasing is observable.

## 2. First client — preconditioned Richardson iteration

For $Az=b$, start at $x_0=0$. One convention for the update is

$$
r_i=Ax_i-b,\qquad x_{i+1}=x_i-C(r_i).
$$

**Mathematical proof.** For a nonnegative error measure $E$, assume each reachable step satisfies $E(x_{i+1}-z)\le\rho E(x_i-z)$ with $0\le\rho<1$. Prove once that

$$
E(x_k-z)\le\rho^k E(-z).
$$

Let the one-step lemma establish this for every solution $z$ of a consistent system. This covers singular graph Laplacians without choosing a distinguished solution. Supply the residual and update together. [`Solver.next`](RealRAM/Refinement.lean) uses $b-Ax$ and addition. Switching the sign inside an arbitrary correction would require an extra hypothesis.

**Algorithmic proof.** Build the body from residual, correction and update commands. Provide a default residual built from operator application and subtraction, and accept a fused implementation with the same contract. After $i$ steps the invariant identifies the stored iterate with $x_i$, preserves both prepared states and $b$, and ensures the next call is valid when $i<k$.

The shared loop needs only the existing [`Hoare.times` rule](RealRAM/Rules.lean). The two equalities below check that this loop reproduces both current programs exactly.

```lean
def iterateCmd (init body : Extended 0) (count : NatExpr 0 true) : Extended 0 :=
  init ;; Cmd.times count body

theorem iterate_spec {init body : Extended 0} {count : NatExpr 0 true}
    {P : Assertion} {I : ℕ → Assertion} {k a c : ℕ}
    (start : Hoare init P (fun s => count.read emptyEnv s = k ∧ I 0 s) a)
    (step : ∀ i, i < k → Hoare body (I i) (I (i + 1)) c) :
    Hoare (iterateCmd init body count) P (I k)
      (a + (count.cost + 1 + k * (c + 2))) :=
  start.seq (Hoare.times count k I c (fun _ h => h) step)

example (S : Solver) :
    S.program = (S.prepare ;; iterateCmd (zeros (header 0) 2) S.body (header 2)) :=
  rfl

example :
    SparseFactor.program =
      iterateCmd (zeros (header 0) 6) SparseFactor.body (.mul (.lit 4) (header 2)) :=
  rfl

end Proposal
```

The equalities check program structure. The main new proof is to derive the `step` premise from compatible service contracts, then recover each solver's correctness theorem through the shared invariant.

For setup cost $S$, initialization cost $I$, count expression $h$ and per-step cost $C_i$ including transfers, the budget is

$$
S+I+\operatorname{cost}(h)+1+\sum_{i=0}^{k-1}(C_i+2).
$$

Use [`Triple.loop`](RealRAM/Rules.lean) for varying costs. With uniform bounds $T_A,T_C$ on reachable calls, linear vector work and constant-cost count access, this gives

$$
S+O(n+1)+k\bigl(T_A+T_C+O(n+1)\bigr).
$$

Keep any additional layout conversion cost explicit. Initialization and setup still count when $k=0$.

**Implementation proof.** Recover these cases through the same algorithmic theorem.

| Case | Required result |
|---|---|
| [Laplacian refinement](RealRAM/Refinement.lean) | Preserve the prepared solver and establish $2^{-k}$ relative error in the Laplacian seminorm for every solution. |
| [Shifted Laplacian](RealRAM/SparseSolve.lean) | Reuse the fused residual and overwrite it with the correction in bank 7. For $q$ supplied factor edits and $k=4p$, recover the query budget $8+5n+4p(26+40n+40m+50q)$. |
| Dense and COO representations of the same system | Use the same correction and mathematical proof. Prove equal iterates for equal exact actions, with different application budgets. Include a COO input with duplicate entries. |

For the shifted system with a good factor, [`SparseFactor.contraction`](RealRAM/SparseFactor.lean) reduces the **squared energy norm** by a factor of at most $2/3$. Since $(2/3)^4\le 1/4$, four steps per bit give $2^{-p}$ relative energy norm error. Preserve the distinction between a supplied good factor and a paid builder in [`sparse_query` and `build_and_query`](UniformCut/SparseSolve.lean). Run the [path and chain checks](UniformCut/SparseChecks.lean) through the adapters.

## 3. Share resource accounting across proofs

[`run`](RealRAM/Machine.lean) measures time and peak natural values on one execution. Keep `Triple` as the default time interface when adding further measurements. The instruction semantics determine every charge. A high-level combinator must construct fixed code and a proof about that code. A mathematical function paired with a claimed cost cannot serve as an implementation.

Use a single family of bound rules parameterized by an ordered resource type with associative, monotone sequencing, an identity and a join for alternative upper bounds. Combine measures componentwise and fold them in execution order over loops, including control costs.

For example, two consecutive calls with time, largest natural and consumed bits $(t,b,r)$ and $(t',b',r')$ give a combined bound

$$
(t,b,r)\otimes(t',b',r')=(t+t',\max(b,b'),r+r').
$$

| Measure on one execution | Sequential composition | Evidence |
|---|---|---|
| Time | Addition | Existing instruction charges |
| Largest natural encountered | Maximum | Every executed subexpression, address, load, counter and bound |
| Random bits consumed | Addition | Cursor movement on a fixed tape |

A branch charges its test and the chosen arm. A worst-case proof can take the join of both arm bounds. Use the **same command** for all projections. Peak live space needs a description of which storage remains live across a call. Taking the maximum of isolated workspace figures can miss retained data.

Keep probability, expectation and numerical error as theorems about executions. For example, adding the numbers of random bits consumed says nothing about independence or failure probability.

## 4. Make a new algorithm easy to prove

Extend [`ram_time`](RealRAM/Automation.lean) so a user can supply the services, invariant and mathematical step lemma, then ask Lean to compose calls, discharge routine frame conditions and normalize the budget. If layouts conflict, leave the incompatible cells and the needed preservation proof visible. Require an explicit conversion command for any paid transfer.

Build on the [existing filter-based big-O definitions](RealRAM/Complexity.lean). Package valid input families with size maps for $n,m,q,k,p$ and add closure lemmas for setup plus queries, finite sums, repeated calls and substitution of primitive bounds. State the logarithm's size parameter in soft-O claims. A useful regression is the [sparse solver bound](RealRAM/SparseSolve.lean) $O((p+1)(n+m+q+1))$ with $p$ fixed or $q=0$. Neither case requires every parameter to tend to infinity.

## 5. Refine the execution model independently

Each refinement adds a specific guarantee. A client can use the strongest one its application needs.

- **Randomness.** Start with a deterministic program on a fixed tape. Track which prefix it consumed. For adaptive calls, prove that the next request depends only on previous observations and that fresh bits have the required conditional law. State timeouts as part of the failure event for bounded trials.
- **Bounded words.** Translate the same program to flat instructions. For sufficiently wide words and corresponding input memories, prove fault-free execution, equivalent outputs and at most $C_P(T+1)$ target steps for a fixed program $P$. Include bank encoding, control labels and compiler temporaries in the width bound. The real arithmetic remains exact.
- **Rational arithmetic.** On rational inputs, prove that casting an exact rational execution to reals preserves results, branch decisions and structured step counts. Separately bound temporary sizes, memory operations and the cost of arithmetic on encoded numbers before claiming a bit bound.
- **Finite precision.** Compare the computed answer with the mathematical accuracy contract. A rounded solver may take different branches. For a client that depends on a particular comparison, prove that rounding preserves it or show that either outcome is acceptable. Reuse [the existing approximate solve contracts](RealRAM/Interfaces.lean) where possible.

## 6. Implementation order and acceptance tests

| Order | Work | Evidence to move on |
|---|---|---|
| 1 | Retain the structured machine, existing proofs and audit. Add joint layouts and preservation lemmas. | Compose two services with one shared vector. Reject a destructive overlap and verify a paid copy. |
| 2 | Add operator and correction contracts, then the generic solver. | Recover both existing solvers and exchange dense and COO implementations without changing the convergence or loop proof. |
| 3 | Add shared resource rules, loop automation and multivariate bounds. | Recover the sparse query budget and derive its asymptotic bound from primitive costs. |
| 4 | Add random tapes, explicit sampling and separate success and runtime theorems. | Implement the weighted and uniform draws in [`CliqueSample`](RealRAM/CliqueSample.lean) for positive integer weights. Prove the law and bound expected work or charge a capped sampler's failure. |
| 5 | Derive word bounds and verify compilation to a bounded-word algebraic RAM. | Transfer [cut scoring](RealRAM/CutEval.lean) to linear target time. Check [singular inversion](RealRAM/Regularity.lean), including the source convention $0/0=0$. |
| 6 | Develop exact rational and finite-precision implementations independently. | Bound intermediate bit lengths and arithmetic costs for integer cut scoring. For [smoothing](RealRAM/Smoothing.lean), turn a per-step error bound $\delta$ into an additive $B\delta$ term, then justify $\delta$ for a concrete representation. |

Introduce the first modules beside the existing ones. Keep public imports and theorem statements stable while migrating clients. Include new proofs in [the axiom audit](Audit.lean) and [kernel replay](Replay.lean).

**The deciding test** is the next spectral algorithm. A Lanczos iteration proof should describe its recurrence, algebraic hypotheses, operator calls and vector work. The dense, sparse and implicit implementations should supply the storage details and their costs once, for every client.
