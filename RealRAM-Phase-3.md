# RealRAM Phase 3 · The algorithm author's interface

## Assignment for Codex

Build milestones K–P of the Lean 4 framework for verified algorithm complexity. The goal is for a researcher to formalize an algorithm in the same terms as a TCS paper. They should define the mathematical operation, choose an implementation strategy, state any oracle assumptions, supply the important invariants, and prove the performance guarantee. The library should generate the program and discharge routine representation and cost obligations.

**The acceptance test is a new client.** A researcher should be able to implement a new algorithm using the public interface, inspect its generated code, and trace its runtime bound to the machine semantics.

### Scope and order

| Milestone | What the author gains | First demonstration |
|---|---|---|
| K | Choose how to implement an equivalent mathematical expression | Graph energy via an edge sum or a Laplacian product |
| L | Analyze an algorithm in oracle calls, then substitute implementations | A shared matrix-vector product and a variable-precision schedule |
| M | Reason about adaptive calls to approximate or randomized subroutines | Iterative refinement with inexact corrections |
| N | Derive multivariate asymptotic bounds from concrete costs | A solver bound with condition number and accuracy parameters |
| O | Use mathematical invariants and high-level program syntax | A bounded iteration with early exit and loop-carried state |
| P | Evaluate the interface on independent algorithms | Six case studies in numerical linear algebra, optimization and graph algorithms |

Start from the verified structured Real RAM, public layouts, `Algorithm` witnesses, `ComputableWithin`, prepared services, checked storage placement, and synthesis and bounding rules from the earlier phases. Inspect the actual checkout and reuse equivalent declarations. The names and snippets below specify desired behavior. Adapt them to the available API.

1. Implement K and L first. Build N on the concrete cost language while developing the deterministic part of M.
2. Add O using the same checked lowering as the proof-driven interface. Use the randomized execution semantics from milestone I for randomized M and P. The deterministic milestones can proceed independently of I.
3. Start the first P case study as soon as O works. Use the results to refine the public interface before attempting the rest. Flat compilation and bit complexity from J are independent of this work.

### Architectural rules

- Keep one path from an author definition to a checked program. Both authoring styles must produce witnesses that use the same machine, layout rules and accounting.
- Preserve one uniform program for all runtime sizes and inputs. Inputs include iteration counts, tolerances, matrices and any preprocessing explicitly supplied by the caller. Mathematical assumptions and proof witnesses do not give the machine free data.
- Separate the mathematical result, the implementation meeting it, and the budget for that implementation. Make each accessible independently. A theorem in `Prop` can hide a witness. A caller who needs code or preservation guarantees should receive an explicit witness in `Type`.
- Keep all unfinished obligations visible. A tactic, cost annotation, planning heuristic or unproved oracle cannot justify an unconditional runtime theorem.
- Keep the user-facing examples free of bank numbers, expression constructors, allocation decisions and interpreter equations. Implementation modules may contain all four.

## K. Mathematical equivalence and implementation selection

### Desired experience

An author defines graph energy as \(x^\top L_G x\). With a weighted edge-list input, the author can choose the implementation

\[
\sum_{e=(u,v)} w_e(x_u-x_v)^2
\]

by proving the equality once. The mathematical interface still speaks about the Laplacian.

```lean
-- Target client syntax. The chosen rule implements the right-hand side.
def energyByEdges : Realization inputs outputs (GraphOf energy) := by
  ram_rewrite energy_eq_edge_sum
  ram_synth
```

### Deliverables

1. **Transport.** Given a certified implementation of `f` and pointwise equality `f x = g x` on the promised domain, construct an implementation of `g` with identical code, layouts, frame and budget. Generalize to relations by proving `R x y → S x y` for every admissible input and every permitted output. Prove the corresponding computability lemmas.
2. **Representation changes.** Mathematical equality alone never justifies a storage conversion. A free view must use the same cells with a proof. Otherwise generate and charge an adapter.
3. **Selection.** Allow several named implementations of one operation. Support an explicit local choice and a deterministic default. Rewriting must be directional, bounded and transparent in diagnostics. If selection depends on runtime data, generate and charge a certified test. A proof about which program happens to be faster cannot serve as a runtime test.
4. **Inspection.** Show the equation used, selected implementation, input assumptions, generated calls and cost formula. An author should be able to override one choice without rewriting the client proof.

### Acceptance

Verify the direct edge sum and a Laplacian product followed by a dot product for the same edge-list input. Prove the direct routine costs \(O(m+1)\) with indexed access to an already stored vector and the product route costs \(O(m+n+1)\). Neither may materialize a dense matrix. Cover isolated vertices, zero edges, parallel edges and self-loops under a documented weight convention. Reject a purported free conversion that requires building an adjacency structure.

## L. Abstract oracle complexity and cost substitution

### Desired experience

Let the author prove a bound in terms of matrix applications, solves, reductions and ordinary RAM work before assigning costs to the calls. Retain call arguments when costs vary with the query.

### Deliverables

- Give each certified call a stable identifier, a mathematical contract and a query type that contains the cost-relevant parameters. Separate one-time preparation, each invocation, repeated local work, data movement and final output.
- Use a symbolic summary or a call trace with a proof connecting it to the generated computation. An erased or linked execution must agree with ordinary `run`. Call records are proof data. An implementation that materializes a trace at runtime must pay for it.
- Prove rules for sequence, reuse of a shared value, branches, bounded loops and early exit. Use branch-specific bounds when available. A maximum is a safe upper bound. Exact counts refer to executed calls.
- Prove substitution by certified implementations. For an executed history \(h\), one useful form is

\[
T(x,h)\le T_{\rm local}(x,h)
 +\sum_{j\in\mathrm{setups}(h)} S_j(x)
 +\sum_{(j,q)\in\mathrm{calls}(h)} Q_j(x,q).
\]

Both sums range over events in execution order. Count preparations by actual instance. Count calls with multiplicity. Define the boundary of each charge so nested services are neither lost nor counted twice. Local work includes query construction and all placement overhead outside the services. If a prepared instance is rebuilt, charge it again.

### Acceptance

- Both uses of `u` in `let u := A x in (dot u u, u + y)` share one application of `A`. Supply a second explicit program computing the product twice and prove its different call count.
- For \(k\) queries at precisions \(p_i=p_0+i\) and a per-query bound \(a+b p_i\), derive total query cost at most \(ka+b(kp_0+k(k-1)/2)\). Keep setup and local work visible. Include \(k=0\).
- Substitute dense and coordinate-list matrix products in one client theorem. Expose the resulting unconditional budgets and any assumptions still present in the abstract theorem.

## M. Approximate, adaptive and randomized oracles

### Contracts

Use a relation `ValidAnswer data query response` for approximate output. For stateful services, include a readiness invariant and a proved transition preserving it. A deterministic outer proof must hold for every permitted sequence of answers, including adversarial choices depending on previous queries.

For randomized services, specify what is conditioned on. If \(H_i\) is the visible history before call \(i\), require a proved conditional failure bound for each reachable good history and the query chosen from it. Fresh tape suffixes may discharge the obligation. Reused randomness or a randomized preprocessing state needs its own proof.

Prove three composition rules.

1. **First failure.** For at most \(k\) calls with conditional bounds \(p_i\) fixed in advance, failure probability is at most \(\sum_{i<k}p_i\). For history-dependent charges use the expectation of the sum over reached good prefixes, or prove a deterministic cap on that sum. Account separately for preprocessing failure.
2. **Expected cost.** Sum conditional expected costs over reached calls, including failed attempts, retries, stopping tests and cleanup. Keep all-path memory safety separate from success.
3. **Accuracy.** From a pathwise invariant \(e_{i+1}\le \rho e_i+\delta_i\), with \(0\le\rho<1\) and \(\delta_i\ge0\), derive

\[
e_k\le\rho^k e_0+\sum_{i<k}\rho^{k-1-i}\delta_i.
\]

Combine this deterministic theorem on good histories with the probabilistic event that all required calls succeed. State explicitly whether a time guarantee holds always, in expectation, or jointly with accuracy.

### Acceptance

Implement `r := b − A x`, `z ← solve(r, precision)`, `x := x + z` for a symmetric positive definite matrix. For \(A x^\star=b\), require a correction satisfying

\[
\|z-A^{-1}r\|_A\le \rho\|A^{-1}r\|_A+\delta_i.
\]

Derive the error recurrence with \(e_i=\|x_i-x^\star\|_A\). Neither the inverse nor the solution is available to the program. Combine the result with L's query accounting. Instantiate a concrete diagonal service and a bounded randomized example with a nonzero failure probability.

Include a counterexample to adaptive reuse. A service secretly chooses \(J\) uniformly from \(N\ge2\) indices once, reveals \(J\) in each response, and fails exactly when queried at \(J\). An independently fixed query fails with probability \(1/N\), while the second query can always fail after observing \(J\). The adaptive rule must not accept the marginal guarantee alone.

## N. Advanced asymptotic automation

### Deliverables

Keep the bound calculus usable for ordinary mathematical functions independently of RAM programs. Connect it to concrete execution budgets through checked lemmas. Extend `ram_bound` rather than adding a second unrelated arithmetic tactic.

| Capability | Required behavior |
|---|---|
| Multivariate Big O | Track the input family, admissible domain, filter and uniform constants. Expose every parameter on which a constant may depend. |
| Soft O | Name the size parameters whose logarithms may be hidden. Expose a witness for the hidden log powers. Never hide accuracy or condition-number dependence by default. |
| Substitution | Require a proof that the inner size map eventually enters the domain of the outer bound, using filter transport or a pointwise bound. |
| Arithmetic | Handle sums, products, maxima, monotonicity, ceilings, logarithms, powers of two and the nonnegativity or range hypotheses they require. |
| Iteration | Provide finite geometric and arithmetic sums, telescoping and potential arguments, affine contraction recurrences and a halving recurrence. |
| Random costs | Reuse M's conditional expectation and stopping rules. Require integrability or a proved finite bound. Preserve the kind of guarantee. |

Expose the inferred concrete bound before simplification. Report the rule and missing side condition when automation stops. Provide one worked derivation with explicit lemmas alongside its automated counterpart.

### Acceptance

Starting with a pointwise budget

\[
T\le S+I+k(M+c_1 n+c_0),
\]

derive a solver corollary under \(S+I,M\in\widetilde O(m+n+1)\), \(\kappa\ge1\), \(0<\varepsilon<1\), and \(k\le \lceil C\sqrt{\kappa}\log(1/\varepsilon)\rceil\) for a uniform nonnegative constant \(C\). The desired result is

\[
T\in\widetilde O\!\left((m+n+1)\sqrt{\kappa}
  (1+\log(1/\varepsilon))\right),
\]

with logs hidden only in \(m+n+2\). Keep a concrete bound for \(k=0\). This is an analysis of a supplied iteration count. Computing that count from spectral or accuracy parameters requires separate verified code.

Test the missing hypotheses explicitly. An edgeless family rules out absorbing \(n\) into \(m+1\) in general. A connected nonempty graph permits the reduction using \(n\le m+1\). A zero-iteration run with nonzero setup rules out dropping the additive setup term. A nonuniform bound with constants depending on \(\varepsilon\) cannot justify a uniform accuracy claim.

## O. Mathematical invariants and high-level programming

### O1. Write invariants about mathematical state

Provide a loop rule whose author-facing invariant has the form `I : ℕ → State → Prop`, with problem data fixed by the surrounding theorem. The library should combine it with the representation of the state, the storage plan and the resource proof.

| Author supplies | Library derives or requests explicitly |
|---|---|
| Initialization and the mathematical induction step | Layout establishment and preservation of the live state |
| A mathematical stopping condition and an exit theorem | Implementation of the test, its cost and the fuel-exhaustion case |
| Domain conditions such as positivity of a denominator | Connection between guarded code and the hypothesis used by the step |
| A progress, potential or error estimate | Composition of certified step costs and the final bound |

Support several loop-carried values, immutable parameters, a runtime cap, early exit, and an iteration-dependent invariant. Mathematical state may contain proof-only quantities such as the exact optimum or the history of residuals. These must not become physical inputs, runtime branch conditions or materialized arrays unless a separate implementation pays for them.

### O2. Two ways to author the same computation

Support mathematical definitions with synthesis and a small imperative front end. The latter should make sequencing, sharing and early exit obvious. The following is illustrative surface syntax.

```lean
ram do
  let mut x := x₀
  let mut r ← residual A b x
  for _ in [0:k] do
    if ← isZero r then break
    let z ← B.apply r
    x ← add x z
    r ← residual A b x
  return (x, r)
```

Limit the initial syntax to certified calls, shared bindings, immutable values, assignment, products, machine-computable conditionals, bounded loops, break and return. A static Lean function may construct syntax. A runtime-dependent Lean continuation, arbitrary `pure` expression, or unchecked host comparison must have no route into the program.

Both styles lower through the same checked plan and yield inspectable `Algorithm` witnesses. Show the generated code, selected implementations, placement, charged moves and unresolved goals on request. Errors should name the source expression that caused the obligation. Provide an escape hatch to supply a certified primitive or a manual lemma locally.

### Acceptance

Implement the displayed computation both ways. Use the mathematical invariant \(r=b-Ax\) together with a separate convergence hypothesis if needed. Prove equal returned values for deterministic implementations. If the loop executes \(t\) updates, the displayed implementation evaluates the residual \(t+1\) times and calls \(B\) exactly \(t\) times. With a pre-body stop test and no test on exhausted fuel, the test count is \(\min(k,t+1)\). Charge the test itself, including the cost of checking a vector.

Test \(k=0\), an initially zero residual, early success, cap exhaustion, and odd and even update counts. Reject a proposed implementation that treats a mathematical norm comparison as a free Boolean input. The two authoring styles can produce programs with different costs. Justify each bound on its own code.

## P. Independent algorithm case studies

Treat these as client tests of the public API. First write the mathematical definition and target statements in a module importing only the public interface and Mathlib. Record where the author needs to descend into the library. Repair reusable abstractions at the library level and rerun the client. Do not introduce an opcode that carries out the case study.

For each case deliver a mathematical theorem, a concrete program, an execution bound, an asymptotic corollary, and an assumptions list. Use a runtime iteration cap. Quantities such as square roots, logarithms, spectral bounds and inverses may appear in the analysis. Any such operation required by the program must be implemented, supplied as explicitly named input, or eliminated by an identity.

### P1. Conjugate gradient · state and early termination

Use an SPD system and \(x_0=0\). Carry the iterate, residual and search direction. Check zero residual before dividing. Prove the residual identity, orthogonality and energy-norm optimality on the reached Krylov space. Derive exact termination by \(n\) updates when the cap permits. With \(t\) executed updates, prove one matrix application per update plus \(O((t+1)(n+1))\) vector and control work, accounting for setup separately. Test zero right-hand side, cap zero and convergence in one step. Instantiate dense and sparse operators.

### P2. Chebyshev iteration · polynomial analysis

For supplied bounds \(0<\ell<u\) on an SPD spectrum, implement the normalized Chebyshev recurrence using arithmetic in the machine. Prove its polynomial identity and the energy-error bound

\[
\|e_k\|_A\le 2\left(\frac{\sqrt{u/\ell}-1}{\sqrt{u/\ell}+1}\right)^k\|e_0\|_A.
\]

Account for initialization and coefficient generation. Handle the equal-endpoint case separately to avoid dividing by \(u-\ell\). Use square roots only in the proof. Recover the iteration-dependent runtime via L and the accuracy corollary via N.

### P3. Lanczos · abstract operators and breakdown

For a symmetric operator and a nonzero start vector, use unnormalized orthogonal vectors. Express the coefficients using dot products and squared norms. Prove the three-term recurrence, mutual orthogonality up to breakdown and the Krylov span property. Stop when the next vector vanishes. Return the coefficients with their normalization convention. Prove one operator application per executed step and distinguish coefficients-only storage from the cost of retaining a basis. Test an eigenvector as the start vector.

### P4. Multiplicative weights · approximate best responses

For a \(d\)-row loss matrix \(A\) with entries in \([0,1]\) and at least one row and column, the row player minimizes and the column player maximizes. At time \(t\), normalize positive weights to \(p_t\). Choose a column whose loss against \(p_t\) is within \(\delta_t\) of the maximum. With its loss vector \(\ell_t\), update \(w_i\gets w_i(1-\eta\ell_{t,i})\) from unit weights, where \(0<\eta\le1/2\).

Prove that for \(T\ge1\) the average row strategy has worst-column loss at most the game value plus

\[
\eta+\frac{\log d}{\eta T}+\frac1T\sum_{t<T}\delta_t.
\]

Prove the theorem for any valid response history, then instantiate an exact scan. Charge normalization, the scan, and maintaining and returning the average. Keep the logarithmic potential in the proof.

### P5. Randomized coordinate descent · conditional expectation

For \(f(x)=\frac12 x^\top A x-b^\top x\), assume \(A\succeq\mu I\) is symmetric with \(\mu>0\) and \(A_{ii}\le L\). Begin with \(n=2^q\ge1\). Draw a fresh uniform coordinate \(i\) and update \(x_i\gets x_i-((Ax)_i-b_i)/A_{ii}\). For the history \(H_t\) before the fresh draw, prove the conditional contraction

\[
\mathbb E[f(x_{t+1})-f^\star\mid H_t]
\le (1-\mu/(nL))(f(x_t)-f^\star).
\]

Derive the \(k\)-step expectation, prove exactly \(kq\) bit draws for the fixed-length sampler, and bound steps including setup and coordinate access. If maintaining a residual, charge its initialization and every update. Include \(n=1\), where sampling needs zero bits.

### P6. Spectral sparsification · sampling and concentration

Start with a nonnegatively weighted undirected graph and a common dyadic retention probability \(p=a/2^b\) with \(0<p\le1\). Retain each edge independently with probability \(p\) and scale each surviving weight by \(1/p\). Prove the sampling law, unbiased Laplacian, expected edge count \(pm\), and costs of drawing, compacting and writing the output. Give distinct worst-case storage and expected output-size guarantees.

Take \(n\ge 2\), \(0<\varepsilon,\delta<1\), and let \(\tau\) bound every edge leverage score \(w_e b_e^\top L_G^+ b_e\), where \(b_e\) is the signed incidence vector. For independent sampling, a target sufficient condition is \(p=1\) or
\[
p\ge 3\tau\varepsilon^{-2}\log(2n/\delta).
\]
Prove this condition or state and justify an alternative with explicit constants. A supplied probability and a proof that it is adequate do not require computing leverage scores. If the algorithm selects the probability from the graph, charge that computation.

Derive the simultaneous quadratic-form guarantee

\[
(1-\varepsilon)L_G\preceq L_H\preceq(1+\varepsilon)L_G
\]

with probability at least \(1-\delta\). Work on the image of the Laplacian or prove an equivalent treatment of its kernel. For the unit-weight complete graph prove \(\tau=2/n\) is valid, round the target probability up to a dyadic value within a factor of two, and cap it at one. Obtain \(O(n\log n)\) expected output edges for fixed accuracy and failure probability. Handle \(p=1\) separately. If the concentration inequality is only available as an assumption, label the spectral theorem conditional, retain the unconditional sampling results, and list the missing lemma.

### How to evaluate the case studies

Prefer a simple baseline to an unproved optimization. For each study, distinguish any supplied data from computed quantities and identify the source of the leading term in its runtime. When two implementations exist, compare them under the same input convention or expose the conversion cost. Record a reproducible command for checking the result.

## Completion criteria

Keep a concise results table for K–P. For each client record the mathematical assumptions, generated implementation, resource theorem, storage convention and remaining side conditions. Identify which tasks required a reusable library improvement. Keep conditional statements visibly distinct from fully instantiated results.

For each milestone run the build, targeted positive and negative checks, transitive axiom audit and kernel replay. Include new library roots and headline declarations in those checks. Do not introduce placeholders, custom axioms or unverified execution shortcuts. A tactic failing on an expression tests the tactic's limits. A mathematical impossibility claim needs a proof.

Deliver a short tutorial showing both authoring styles on the same algorithm, the generated call summary and concrete cost, the asymptotic derivation and one implementation swap. Report outstanding work per milestone and keep independent cases moving if a mathematical lemma remains open.

**Final criterion.** A new client should have to explain why its algorithm works, how many times it invokes each primitive, and which hypotheses make its analysis valid. The framework should supply the storage proofs, machine-level composition and routine cost arithmetic.
