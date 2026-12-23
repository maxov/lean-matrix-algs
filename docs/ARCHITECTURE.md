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
   batches and randomized discrepancy rounding. Revisit design choices that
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

**Layout experiment.** In a disposable copy reverse the ten entries of
`savedRound` in `Algorithms/Graph/FairFlow/SaveRound.lean`. This changes
the physical order of the spilled values and the restore instructions,
keeping the same capacity. With that single source change, 174 modules
rebuilt and these targets passed unchanged.

```sh
lake build Tests.Graph.MatchingRound Examples.Congestion \
  Applications.Cut.Uniform.Reference.Complete Applications.Cut.Uniform.Family.Run \
  Applications.Cut.Uniform.Fixed.Verified
```

## Next

Consolidate deadline reasoning shared by sampling, solver calls and the three
UniformCut executions. Keep the instruction clock independent of the risk
calculation. Check the actual returned mask across register banks.
