# Making verified algorithms easier to write

**Goal.** An author combining verified algorithms should spend most of the
proof on the mathematics. State the algorithm, prove its invariants, and
derive the cost and success bounds. Repetition hidden in helpers still counts.

## Working agreement

Work on `codex/computation-architecture` in `/tmp/lean-matrix-algs-architecture`.
Start from `f5e6251`. Read this record after a context reset. Verify each
milestone, record the result and next step here, commit and continue. Leave
merges and pushes to the user.

Foundations owns pure mathematics. Computation extends the pinned CSLib
Frontier locally. Algorithms owns reusable implementations and mathematical
contracts. Applications owns reductions and research results. Reorganize
freely. Keep layouts, offsets, scratch arithmetic and register proofs with
their owners. Expose results, retained objects, costs and failure guarantees.
Check Frontier and existing local tools before generalizing. Move machinery
into Computation when unrelated clients need it. Remove duplication and
obsolete interfaces when their clients have migrated.

## Milestones and acceptance tests

1. Prove a complete congestion round through sign selection, split, fair
   flow, transfer extraction, sparse history and game update. Use it through
   trimming, recursive regions, worklists and the verified hierarchy.
2. Follow the running program through UniformCut input, numerical game,
   returned cut and halt for reference, size-indexed and fixed programs.
3. Exercise the contracts independently on Laplacian solves, NonuniformCut
   batches and discrepancy rounding. Revisit design choices that
   assume a particular client's layout or lifetime.
4. Consolidate shared tools and audit remaining families in dependency order.
   Replace repeated machine reasoning in composition proofs. Check consumers
   of generic infrastructure and duplication against Frontier.
5. Verify a new nontrivial algorithm and cost through opaque public interfaces
   without changing Computation. Vary a storage representation independently
   and check unchanged high-level proofs. Provide examples, before/after
   comparisons, an author guide and automated dependency and interface tests.
6. Run `bash scripts/verify.sh` including the full build, audits and kernel
   replay. Preserve or strengthen uniformity, correctness, time, word size,
   space and probability bounds at every step. Include allocation, conversion,
   copies and failure events. No stronger caller assumptions, new axioms or
   proof gaps.

## 1. Congestion hierarchy

The [single-round test](../Tests/Graph/MatchingRound.lean) verifies
`playRound` with the actual solver on the compact graph. It hides the
implementations of the draw, projection, guard, split, extraction and layer
writer. The test assumes a live region and legal represented position. It
uses the current row of the sampled tape, preserves the forest and tables,
and proves the next position legal at a cost of
`(11 + rate) * regionCharge + 2`. The indexed loop pays its own tests.
A stopped position still consumes a draw and advances its cursor.

Previously `RoundFrame.play` interleaved the legality proof and loop with
`read.seq (run.seq advance.within)` and four nested memory equalities.
[The loop](../Algorithms/Graph/FairFlow/PlayGame.lean) now calls
`fr.turn` and composes preservation by `keep.trans safe`. The block still
runs those three operations. Five users of the history header now use
`StoredLayers.atCursor` to identify the stored history at a given address.

[Pruning](../Algorithms/Graph/FairFlow/CompilePrune.lean) consumes a
`RoundStep` built by `MatchingReplies.updates` and one proof of the
alternative workspace requirements. [Forest construction](../Algorithms/Graph/FairFlow/CompileForest.lean)
uses matching, recording, trimming and mask contracts without register
arithmetic. The existing measured worklist still charges the local mask
on reachable regions and preserves the outstanding stack.

**Verification.** Full build, root check, import tests, compiled import check
and dependency audit passed. Compared to `f5e6251`, Lean checked 31,271
previous public types and 10,949 definition bodies with zero changes up to
definitional equality. The added test and proof interfaces increase the
source size. The principal gain is independent verification of a single
concrete iteration.

**Layout experiment.** Run [the layout check](../scripts/check-round-layout.py) with
`python3 scripts/check-round-layout.py`. It reverses the ten entries of
`savedRound` in a temporary copy of `Algorithms/Graph/FairFlow/SaveRound.lean`. This changes
the physical order of the spilled values and the restore instructions,
keeping the same capacity. With that single source change, 174 modules
rebuilt and these targets passed unchanged.

```sh
lake build Tests.Graph.MatchingRound Examples.Congestion \
  Applications.Cut.Uniform.Reference.Complete Applications.Cut.Uniform.Family.Run \
  Applications.Cut.Uniform.Fixed.Verified
```

## 2. Three UniformCut executions

Timing and risk have different addition rules. In deadline mode a CPU
step uses time and adds zero failure mass. A typical proof used to expand
`Score.pay`, rewrite two zeros and apply `Bound.cpu`. It now reads
`refine (Bound.cpu place.right run ?_).deadline timed`. The same rule
works for the graph sign sampler, an adaptive loop and the numerical
solver. The time requirement stays on the theorem. Expected cost still
uses the full price.

[Block.finish](../Computation/Random/Online/Extend.lean) checks the actual
return register, validates its move, transports the answer and charges one
halt. The reference, size-indexed and fixed programs share the end of the
proof. The [fixed program](../Applications/Cut/Uniform/Fixed/Reference.lean)
still pays for installing its input and running the game. The return
predicate is independent of the number of registers. Neither new rule
replaces a Frontier primitive. Both operate on the local online score.
The reference proof of `finish_game` now ends as follows. The arguments
`ok`, `ret` and `key` prove the answer, register identity and valid move.

```diff
-  have stop := (algorithm H).halt (s := source H) (x := z.2) 8 fit (by rw [← ret]; exact key)
-  have last := Bound.halt (v := score) (H := totalTime H) stop (le_refl (0:ℝ))
-    (by rw [← ret,Prod.mk.eta]; simp [score,failureScore,Score.timed,Random.miss,ok])
-  simpa only [score,failureScore,Score.timed,Score.pay,mul_zero,add_zero] using! last
+  exact (algorithm H).finish 8 fit ok ret key
```

**Verification.** Full build, dependency audit and compiled import check
passed. The baseline comparison passed for all 31,271 types and 10,949
definition bodies after explicitly referencing Lean's on-demand
`TurnComplete.congr_simp` in the comparison client. The changed proof
no longer causes Lean to generate that lemma during the library build.

## Independent author experiment

[Alternating corrections](../Examples/Alternating.lean) solves a linear
system by applying two different preconditioners in succession, with a
fresh residual between them. For the combined operator `R + S(I - AR)`,
the author proves its algebra, price, and the error factor `(σρ)^k` under
two contraction hypotheses. The instruction bound through halt is
`k*(2*T+2*U+V+78*n+326)+23` under the component prices and solver fit.
The encoded request includes two copies each of A and R. The bound starts
at this encoding and makes no claim about preparing it from a single copy.

**Verification.** The entire example also compiled against the original
`f5e6251` library with the component implementations locally irreducible.
No edits to Computation or any solver were needed.

## 3. Independent clients

* [Laplacian solve](../Algorithms/Laplacian/Solve/Program.lean) and
  [its parameterized entry](../Algorithms/Laplacian/Solve/Setup.lean)
  share `Built.query`. It derives room from the sparse operation cap,
  charges by draws on this path, verifies the returned vector and retains
  both input and packed factor. The call is valid even on an inaccurate
  path. Spectral assumptions enter the accuracy proof. `Built.result`
  serves both entry points that return the factor itself.
* [Row-major arrays](../Algorithms/Matrix/RowMajor/Array.lean) belong in
  Algorithms. NonuniformCut previously inverted a flattened index to
  reassemble the score matrix. The [loop](../Applications/Cut/Nonuniform/Batch/Loop.lean)
  now uses `flat_of_rows h.fit.fits fun i => g.done i i.isLt`. The same
  result handles Gram storage and discrepancy basis extension. The reverse
  view `rowAt` carries the row's width proof. Both work for empty matrices.
* [Rounding levels](../Applications/Discrepancy/Rounding/RoundLevels.lean)
  use opaque `Freezes` and `Moves` contracts. The schedule states which
  direction, active coordinates and orientations are needed. Mathlib's
  list sum bound replaces a custom induction. The search charges the final
  stop test even at zero fuel. This deterministic call accounting result
  excludes matrix construction and potential evaluation. It does not by
  itself establish one assembled RAM program for the entire algorithm.

The NonuniformCut batch proof after the scan illustrates the boundary.
It knows each row is complete. The matrix implementation proves the
division and remainder identity once, with no extra data movement.

```diff
-  refine ⟨b,(exec_word (Nat.two_pow_pos w)).within.seq run,g.toReady,h.fit.fits,?_⟩
-  intro v
-  have e : v.modNat.val+a.n*v.divNat.val = v.val :=
-    congrArg Fin.val (finProdFinEquiv.apply_symm_apply v)
-  have eq : rows a+v.val = row a v.divNat.val+v.modNat.val := by
-    unfold row
-    rw [mul_comm v.divNat.val a.n]
-    omega
-  rw [eq]
-  exact g.done v.divNat v.divNat.isLt v.modNat
+  exact ⟨b,(exec_word (Nat.two_pow_pos w)).within.seq run,g.toReady,
+    MatrixAlgorithms.Dense.flat_of_rows h.fit.fits fun i => g.done i i.isLt⟩
```

**Verification.** Full build and dependency audit passed. The comparison
checked all old types. The extracted freeze contract moved a generated proof
inside `LevelRuns`. Re-elaborating the original predicate and comparing
it with the new one by `rfl` succeeded. The other definition bodies also
passed comparison. No new Computation interfaces were needed here.

## 4. Common machine reasoning

The finite register checks use Frontier's enumeration and the existing
`Frame.reg_of_untouched` proof. `Frame.saved` checks one register,
`Frame.savedList` a list, and `Frame.registers` bounds writes to a set
while permitting stores. Only `Frame.scratch` also certifies unchanged
memory. The old `Elimination.keeps` wrapper has been removed. The
[sort proof](../Algorithms/Matrix/Order/TournamentSort.lean) now checks
the threshold once for median and quantile. No caller outside Computation
needs to induct over instructions to prove register preservation.

[Word capacity](../Computation/RAM/Bounds.lean) uses Frontier's
`fits_of_lt_pow` and `logWidth_mono`. A factor `2^b` and a polynomial of
degree d need a width multiplier of b+d. Unlike the general multiplier
bound with coefficient D+d in Frontier's WordRAM.OfTuring, this retains
the eight-bit multiplier for `64*(n+1)^2`. The inequality is non-strict.
The caller checks strict bounds for any pointer it must represent.

**Evidence.** The [client check](../scripts/check_clients.py) follows
compiled types and bodies, including private helpers. It counts 238
Computation modules used by production and 13 more used by named tests
or examples. These include the explicit-tape sampler, rollback, the
negation tutorial and a bit compilation certificate. The one tactic
module expands before kernel checking. The two remaining files just
re-export imports. These counts measure module usage. They do not imply
that every lemma has a client. Imports alone do not count. The check
also requires six examples and the round test to use their public results.

**Verification.** Full build, dependency audit, client checks and seven
script tests passed. Lean compared 31,268 original types and 10,947
definition bodies including on-demand equations. Checked the retired
`keeps` statement via `Frame.saved` and proved the new Boolean `saves`
predicate equal to the old match by cases. Its generated match helper
is no longer needed.

## 5. Other families and shared pivot proofs

[Gather](../Algorithms/Streams/Gather.lean) uses record iteration and one
saved-register check. [Discovery](../Algorithms/Structures/Traversal/DiscoveryLoop.lean)
has a worklist invariant for the remaining forest. Neither needs a new
loop rule. [Sequence storage](../Algorithms/Structures/Sequence/PathInstall.lean)
now proves room for a log with an optional stack once. Denominator uses
the integer search frame and a scratch check. Both solver envelopes use
Mathlib's finite sum bound. Tape, journal and simulation contracts have
independent checked clients. Keeping them separate avoids a common
interface that assumes online sampling or a particular encoding.

The [five pivot variants](../Algorithms/Laplacian/Factor/Storage/Step/Transition.lean)
used to rebuild the rows, live set, pool and remaining draw count in each
round. In the [uniform round](../Algorithms/Laplacian/Factor/Uniform/Round.lean),
the pivot policy chooses a vertex. `h.project` saves the column for any
future sample. The sampler supplies the new edges and its own cost law.
`h.advance` writes them and recovers the next state given the new source.
The [low-degree implementation](../Algorithms/Laplacian/Factor/LowDegree/Round.lean)
also updates counters and accounts for retries. These are rules for
elimination, so they stay with the factor representation.

The five proofs lost 27–29 lines each. Across the eleven affected Laplacian
files including new helpers, 983 lines became 925. The register checks
for marking and setting up ticket rows are proved once in
[the common feed](../Algorithms/Laplacian/Factor/Storage/Step/Feed.lean).
Every program still pays for executing those instructions.

**Verification.** Full build and audit passed for 56,630 declarations.
The comparison with the original branch passed again for 31,268 types
and 10,947 definition bodies, with the same separate checks as above.

## 6. Public clients and migration

The [author guide](../CONTRIBUTING.md#compose-existing-algorithms) starts
with two worked proofs. The [dependency checks](DEPENDENCIES.md#checking-a-new-client)
look at actual compiled references. The [migration tool](MIGRATION.md)
expands the twelve retired imports into the same dependencies as before.
These entry points contained no implementations. Existing clients must
rewrite those imports. The Lean namespaces have stayed in place.

[The overlap check](../scripts/Frontier.lean) compares public statements
and definition bodies against the pinned imported CSLib libraries. A
temporary copy of `fits_of_lt_pow` with renamed arguments was rejected.
The check skips generated matchers and repeated names for equations.
Equivalent statements expressed differently still need human review.

**Final verification.** `bash scripts/verify.sh` passed. The audit covered
56,630 declarations and the fresh kernel replay covered all 2,562 modules.
The suite checked seven script tests, 14 snippets, 544 focused imports,
13 production roots and all twelve migrated clients. Repeating the layout
experiment on the final sources rebuilt 174 modules successfully.

Relative to `f5e6251`, Lean source in Applications shrank by 135 lines,
Algorithms grew by 26 and Computation including its root grew by 39.
The total is 70 lines smaller before counting tests, documentation,
tooling or retired import files. For the next algorithm, start with
the [worked examples](../Examples/README.md). Review any new machine
obligations that appear in clients and measure their cost across helpers
and callers before generalizing.
