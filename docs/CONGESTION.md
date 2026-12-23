# Bottom-up congestion approximators

Jason Li, Satish Rao and Di Wang, [*Congestion-Approximators from the Bottom Up*](https://arxiv.org/abs/2407.04976v3), [SODA 2025, pp. 2111–2131](https://doi.org/10.1137/1.9781611978322.68). The section and theorem numbers below refer to [arXiv v3](https://arxiv.org/pdf/2407.04976v3).

Start with [Network.verified_approximator](../Algorithms/Graph/FairFlow/VerifiedApproximator.lean) for the complete program. See [sampled_approximator](../Algorithms/Graph/FairFlow/Theory/Normalize.lean) for the randomized construction with the fair solver, [sampled_execution](../Algorithms/Graph/FairFlow/Execution.lean) for the joint execution certificate and [RAM.numerical](../Applications/Cut/Uniform/Reference/Numerical.lean) for the application to uniform cut. [Two small paths](#why-the-trimming-call-changes) refute the compatibility assertion in Claim B.1 and the delivery assertion in Claim B.2. The formalization uses corrected trimming. The [work analysis](#work-and-external-results) distinguishes the program’s instruction count from the price assumptions of other applications.

**Input and guarantee.** The [general theorem](../Algorithms/Graph/FairFlow/VerifiedApproximator.lean) takes a finite undirected network with nonnegative real capacities. It allows loops, parallel edges, disconnected components and isolated vertices. Drop zero-capacity edges and take μ to be the smallest remaining capacity, or 1 if none remain. Let b be one plus the base-two integer logarithm of 4n³ + ⌈2∑ₑ cₑ/μ⌉, using zero for the integer logarithm of zero. With a uniform sign tape, failure probability is at most 2⁻ᵇ. A single successful family works for all demands on the original graph with approximation factor at most 2⁵⁶ b⁷. [sampled_evaluates](../Algorithms/Graph/FairFlow/Apply.lean) includes both sparse products at address width 2b+10.

[Queries.verified](../Algorithms/Graph/Queries/Run.lean) builds and applies the
approximator in one execution. The [instruction breakdown](#applying-the-approximator)
includes saving inputs, computing boundary weights and serving a batch of mixed
forward and transpose requests.

**Using one result for several demands.** The [separate product example](../Examples/Congestion.lean)
proves that if every demand passes at its proposed nonnegative threshold,
flows exist with total absolute load on each edge at most its capacity
times 2⁵⁶ b⁷ times the sum of the thresholds. The batch may be chosen
after the rows are returned. The [success event](../Algorithms/Graph/FairFlow/ApproximatorRun.lean)
applies to all batches, so there is no factor for the number of queries in
the failure probability. Each forward product costs at most 20(b+1)n + 25
instructions from its own encoded coordinate table and vector through halt.
Encoding that input, testing the resulting inequalities and constructing
flows are outside this product bound. For an application that actually
reads the stored rows during execution, see the
[UniformCut workflow](../Applications/README.md#from-an-input-graph-to-a-cut).

**Execution model.** [Network.same_approximator](../Algorithms/Graph/FairFlow/ApproximatorShape.lean) proves that the vertex count n, original edge count m, live edge count and b determine the entire program, word width and deadline. The [25-register algebraic RAM](../Algorithms/Graph/FairFlow/OnlineApprox.lean) starts from the original arrays, uses exact real operations and requests one uniform bit at a time. It computes the fair flows, extracts the shipments and writes the refined partitions. The failure bound includes faults, missed deadlines and incorrect results. The caller supplies no solver, extraction procedure or cost hypothesis. The [instruction deadline](../Algorithms/Graph/FairFlow/ApproximatorCost.lean) is at most 2⁵⁶⁰ b⁵¹(n + 2m + 1). The [expected number of bit requests](../Algorithms/Graph/FairFlow/Bits.lean) is at most 6,193,152 b⁴n, counting unsuccessful runs too.

[**Computing the unit**](../Algorithms/Graph/FairFlow/Units.lean) takes three length-prefixed arrays of endpoints and weights followed by n. The [RAM scan](../Algorithms/Graph/Incidence/Unit.lean) scales the weights in place and appends μ in at most 21m + 28 instructions through halt. The output keeps the original slots, including all zeros.

[**Removing zeros**](../Algorithms/Graph/FairFlow/Compress.lean) uses the same scan followed by [stable sparse compaction](../Algorithms/Matrix/Sparse/Compress.lean). The [combined program](../Algorithms/Graph/Incidence/Compress.lean) takes at most 65m + 75 instructions through halt, including normalization. Its result contains n, μ, the original edge numbers and the three length-prefixed arrays for the normalized network. Parallel edges keep their relative order. The hierarchy builder runs on [solverGraph](../Algorithms/Graph/FairFlow/Theory/Normalize.lean) in this physical order. Renumbering can change how ties are resolved. The proof uses the [induced numbering](../Foundations/Sequence/Suborder.lean) of the live edges. The [renumbering theorem](../Algorithms/Graph/Congestion/Theory/Reindex.lean) preserves the all-demand guarantee for every permutation of the retained edges.

[**Computing b**](../Algorithms/Graph/FairFlow/Budget.lean) starts from the original graph encoding and returns b followed by the compact result above. The [program](../Algorithms/Graph/Incidence/Budget.lean) reuses the scaled weights for the sum. It uses the same [field doubling routine](../Computation/IntegerSearch/FieldLog.lean) as Kyng–Sachdeva, so the exponent fits a word even if the power is too large. The bound of 71m + 4b + 99 instructions through halt includes scaling and compaction. Address width is logarithmic in n + m + b. This count uses exact field operations.

**Fair-bit generation.** [sampled_bits](../Algorithms/Graph/FairFlow/Bits.lean) uses the [Kyng–Sachdeva randomness framework](DISCRETE_RANDOMNESS.md) to generate all signs on the Frontier word RAM. Give the vertices any fixed numbering. The [row-major layout](../Computation/Random/Sampling/Words/Layout.lean) indexes the buffer by level, recursion depth, game round and vertex. Sibling calls share the same row. The generator uses width 5b + 23, at most N fair queries and at most 6N + 3 instructions through halt, where N ≤ 6,193,152 b⁴ n. The theorem transfers the same failure bound to the generated table, including both sparse evaluation guarantees. The time here covers the source alone.

[**Online generation**](../Algorithms/Graph/FairFlow/Online.lean) uses the same [online RAM](EXACT_RANDOMNESS.md) as the low-degree Kyng–Sachdeva algorithm. [Buffer.fill_spec](../Computation/Random/Online/Buffer.lean) generates a random table in a running program. The caller supplies six registers and a fitting range. The standalone sign program starts with the length, base, cursor and unit loaded. It has deadline 15N + 3, mean query count at most N, and an allowance of 15N + 12 changed cells across both memories. Failure includes a timeout. On success, every sign is in the requested cell and memory after the table is unchanged.

[**From raw arrays to signs**](../Algorithms/Graph/FairFlow/Raw.lean) combines graph preparation and online generation in one fixed program. The [19-step adapter](../Algorithms/Graph/FairFlow/SignCount.lean) reads b, n and the retained edge count from the prepared graph. It computes N and puts the first sign immediately after the last weight. The deadline is T = 71m + 4b + 15N + 120, including halt. The width is one plus the larger of 5b + 23 and the graph preparation width. The program uses at most T + 9 changed cells across both memories and at most N fair queries in expectation. With failure probability at most 2⁻ᵇ, including timeout, it preserves the prepared graph, installs the certified signs and leaves memory beyond the table unchanged. This deadline ends at sampling. It excludes hierarchy construction and later flow calls.

[**Naming the generated blocks**](../Algorithms/Graph/Congestion/Theory/LeafLabels.lean) uses the first vertex of each nonempty terminal region in input order. Filtering the parent order preserves that order in the children. [Disjoint children](../Foundations/Sequence/BlockLabels.lean) concatenate their lists of writes, giving exactly one record per vertex, even on failed tapes. The next level uses these concrete names. [Step.relabel](../Algorithms/Graph/Congestion/Theory/Relabel.lean) carries the mixing and transfer guarantees across the change of names. Given the records, [write_level](../Algorithms/Graph/Congestion/WriteLabels.lean) appends the row after earlier rows using [word scatter](../Algorithms/Streams/WordScatter.lean) in at most 8n + 2 instructions. The [level installer](../Algorithms/Graph/Congestion/InstallLevel.lean) can instead start with length-prefixed vertex lists for the nonempty leaves. It [pairs each vertex with its first group member](../Algorithms/Matrix/Indexed/GroupStream.lean) and scatters the pairs in at most 25n + 7 instructions total, using 2n temporary cells.

[**Traversing one level**](../Algorithms/Graph/Congestion/Theory/Walk.lean) uses an explicit stack. At depth budget D it holds at most D + 1 pending regions. Starting at A, the sum of one plus the region size over all popped frames is at most (3D + 1) times the region size of A, plus one. This counts records, including terminal frames. Given a split mask, [split_region](../Algorithms/Graph/Congestion/SplitRegion.lean) writes both child lists in at most 20|A| + 7 instructions. It needs only the mask values in A. [repack_spec](../Algorithms/Graph/Congestion/RepackRegion.lean) puts the children back in the same space and computes their lengths in at most 27|A| + 16 instructions including the split. [appendGroup_spec](../Algorithms/Matrix/Indexed/PackGroup.lean) emits a terminal list in at most 7|A| + 10 instructions and skips empty groups.

[The RAM controller](../Algorithms/Graph/Congestion/RegionLoop.lean) pops two-word records and dispatches both branches. Its output stream, pending vertices, mask, scratch array and stack use 5n + 2(D + 1) cells in total, plus any additional space used by the decision routine. If that routine costs at most H times (region size + 1), the loop costs at most (H + 34) times the traversal bound, plus two. At zero remaining depth the controller skips the routine entirely. [Prepares](../Algorithms/Graph/Congestion/RegionLoop.lean) still requires the positive-depth decisions, including the actual split mask and child depths for each reachable region.

[The decision routine](../Algorithms/Graph/Congestion/DecideRegion.lean) separates two local tasks. The first computes the parent weight. Only a positive result calls the second routine, which produces the trim mask and the right child's weight. [The shrink test](../Algorithms/Graph/Congestion/Shrink.lean) computes both depths in at most seven instructions. It recurses on the right if the child weight is at most 71/72 of the parent weight, including equality. The combined decision bound adds eight to the sum of the two per-record prices. The next two results implement the first task.

[Measuring a region](../Algorithms/Graph/Congestion/MeasureRegion.lean) takes at most 13 times its region size plus six instructions. It needs a linked adjacency directory and a table containing the previous label for each active vertex and a sentinel for every other vertex. The [row scan](../Algorithms/Matrix/Indexed/SumRows.lean) leaves memory unchanged. The charge includes the two incidences of a loop, whose contribution is zero. Preparing the directory and restricted labels is outside this bound.

[The combined weight pass](../Algorithms/Graph/Congestion/Weigh.lean) reads the previous row and uses a [sparse copy and reset](../Algorithms/Matrix/Indexed/SparseCopy.lean) to install and remove just the active labels. It restores all memory and takes at most 29 times the region size plus 20 instructions. [weightedHierarchy](../Algorithms/Graph/Congestion/WeightedHierarchy.lean) includes this pass at all levels. Given the adjacency directory, an initially blank label table, and an identity row, it returns the identity followed by the generated rows in the order required by suffix refinement. If the remaining callback costs H per unit of traversal work, the local price in the controller is H + 37. This version expects a mask and the right child’s weight.

[The mask-only interface](../Algorithms/Graph/Congestion/MaskedHierarchy.lean) computes the right child’s weight using the same pass. [Four saved registers](../Computation/Record/WithSaved.lean) fit in the two available descriptor slots after a positive-depth pop. The temporary split is used to weigh the right child before the controller commits the split. This costs at most 49 times (region size + 1), including both saves and restores. The local price is now H + 86 where H covers only generating the trim mask. The machine still requires prepared graph tables and a mask routine implementing the cut-matching and trimming computation on the supplied draws.

[Running from the graph arrays](../Algorithms/Graph/Congestion/GraphHierarchy.lean) removes the prepared-table premise. With n vertices and m edges, [building adjacency](../Algorithms/Graph/Congestion/BuildAdjacency.lean) takes 6n + 27m + 15 instructions and n + 6m cells. Both records of a self-loop go into the same list. The full setup, including adjacency, the label table, the identity row and the initial depth, costs at most 18n + 27m + 35 instructions. The caller supplies the vertex count, level count and graph and scratch addresses. Cells from 3 up to the scratch base and cells at or above the workspace limit survive all levels. The remaining local routine must produce the correct trim mask on each reached positive-weight region with positive depth.

[The local mask contract](../Algorithms/Graph/FairFlow/MaskCall.lean) provides the visit’s solver guarantees, the graph directory, all preceding partition rows and the current draw in memory. [The stack invariant](../Algorithms/Graph/Congestion/RegionDraw.lean) identifies this draw by subtracting the remaining depth from the initial depth. Siblings use the same row even if the first sibling required more recursive calls. [LocalMask.fromTable](../Algorithms/Graph/FairFlow/VisitMask.lean) supplies these inputs at every call from one stored tape and its measured visit certificate.

[The draw lookup](../Algorithms/Graph/FairFlow/LocateDraw.lean) uses 20 instructions to recover the level, locate the current draw and obtain the round count. Positive weight guarantees a nonzero vertex count for both divisions. [The indexed bit reader](../Algorithms/Matrix/Indexed/BitGather.lean) reads just the listed vertices. [Call.gather](../Algorithms/Graph/FairFlow/ReadRound.lean) writes the corresponding signs in stable regional order for any round in at most 11 instructions per vertex plus five. The first such vector is exactly the projection of the initial game state. Later rounds require applying the previous sparse updates to the new vector. The game replies and trimming still have to produce the final mask.

[The matching loop](../Algorithms/Graph/FairFlow/PlayGame.lean) reads one sign row per iteration and advances its pointer and countdown in two instructions. [LocalMask.of_rounds](../Algorithms/Graph/FairFlow/MatchRegion.lean) reduces the local mask requirement to two routines sharing a representation of a game position. The update must apply earlier layers and implement the next position, including the stopped case. The trim must return a mask for the result of pruning and trimming the complement of the final active set. If their respective prices per unit of regional work are H and F, the combined price is 22 + T(H + 15) + F for T rounds.

[LocalMask.of_replies](../Algorithms/Graph/FairFlow/PlayLayers.lean) includes initialization and the projection step of every update. It initializes the active column to ones and the matrix history to empty. [The projection routine](../Algorithms/Graph/FairFlow/ProjectionCall.lean) saves ten live registers, applies the stored matrices in stable regional order, then restores the registers. With i preceding rounds and regional size S, it costs at most i(75S + 23) + 47. [The sparse chain](../Algorithms/Matrix/Sparse/Chain.lean) needs one temporary vector and reuses the same stored matrices for every new sign vector. The outstanding reply must use the projection and active set to implement the matching response and record its update. The trim must convert the final active column into the selected mask.

[Network.compile_game](../Algorithms/Graph/FairFlow/CompileGame.lean) includes the stopping test and reserves space for the full projection history. The [mass scan](../Algorithms/Graph/FairFlow/MassStep.lean) writes the original regional weights after the matrices and takes their dot product with the current active column. The [guard](../Algorithms/Graph/FairFlow/GuardReply.lean) leaves the position unchanged when at most 11/12 of the original mass remains, including equality. On other rounds it supplies the reply with the active mass, root weights and current projection. The two outstanding program hypotheses are `LiveReplies` for these rounds and `Trims` for the final position. With respective prices H and F the local price is 31 + T(75T + H + 138) + 2 + F. This includes replaying all prior projections.

[Network.compile_split](../Algorithms/Graph/FairFlow/CompileSplit.lean) also computes the source side for each non-stopped round. The [weighted split](../Algorithms/Matrix/Order/MaskedSplit.lean) sets inactive weights to zero and clears inactive flags after selecting the strict side. This second step matters because a zero-weight key can still lie below the median. [Zero-weight padding](../Algorithms/Graph/Congestion/Theory/PaddedSplit.lean) and [reindexing](../Algorithms/Matrix/Order/SplitOrder.lean) prove that the flags agree with the split on the active set, including ties. The [round call](../Algorithms/Graph/FairFlow/SelectSide.lean) preserves the root weights, projection and matrix history. For n regional vertices it uses 6n + 16 extra cells, shared across rounds. Its additional price per round is at most (21(b + 7) + 76)(S + 1). The remaining program hypotheses are `SplitReplies`, which uses the computed side to obtain and record a matching response, and `Trims`, which computes the final mask.

[Network.compile_spokes](../Algorithms/Graph/FairFlow/CompileSpokes.lean) adds the root, source and sink capacity columns for the matching call. The [three affine forms](../Algorithms/Graph/FairFlow/SpokeForms.lean) use the active flag, the selected flag and the root weight of each vertex. A vertex outside the active set still receives the source buffer. [The program](../Algorithms/Graph/FairFlow/SpokeCall.lean) reuses the sorting workspace, keeps the selected side, and costs at most 48n + 91 instructions per non-stopped round. [The shared kernel](../Algorithms/Matrix/Vector/AffineRows.lean) handles any fixed list of such forms. The matching program still has to build and solve the compact fair-cut instance, extract the matching and record the new layer. The final trimming program is also a hypothesis.

[Network.compile_trim](../Algorithms/Graph/FairFlow/CompileTrim.lean) computes the initial trimming supply and expands the final compact flags into the global mask. [The supply scan](../Algorithms/Graph/FairFlow/StartTrim.lean) counts capacity from each active vertex to removed vertices in the same region, ignoring edges to other regions. It reuses the space for the retired matrix history. The remaining `CompactTrims` program receives this supply and the active flags and must compute the trimmed set in regional order. [Mask expansion](../Algorithms/Graph/FairFlow/ExpandFlags.lean) costs at most 8n + 6 instructions for n regional vertices.

[RoundFrame.prune](../Algorithms/Graph/FairFlow/PruneCall.lean) executes all the pruning tests given shared label and capacity tables. [The initializer](../Algorithms/Graph/FairFlow/PreparePrune.lean) complements the active flags. Each test adds the vertices of any block whose regional supply exceeds its scaled global boundary capacity. [Grouping by the last selected row](../Algorithms/Matrix/Indexed/GroupLabels.lean) leaves untouched labels alone. [The scan](../Algorithms/Matrix/Indexed/SelectedScan.lean) takes at most k(60n + 38) + 2 instructions for k levels and n regional vertices. [The equivalence proof](../Algorithms/Graph/FairFlow/PruneOrder.lean) accounts for the computed labels and the traversal's vertex order. [WeightInput.buildTables](../Algorithms/Graph/FairFlow/BuildTables.lean) builds the shared tables from the hierarchy prefix and the adjacency directory for a nonempty vertex set. It refines a copy of the prefix. For each row it sums boundary degrees by block and returns the global capacity at every vertex. [TableMask.fromTable](../Algorithms/Graph/FairFlow/TableMask.lean) schedules this once per level and preserves the tables across all regional calls.

[Network.compile_prune](../Algorithms/Graph/FairFlow/CompilePrune.lean) includes this setup, the game and the scan in the online run from the raw graph. The [row builder contract](../Algorithms/Graph/FairFlow/BuildRows.lean) lets both traversal versions share the sampler, suffix refinement, width selection and deadline proof. The [setup cost](../Algorithms/Graph/FairFlow/TablePrice.lean) adds 160(b + 1) to the regional price in the deadline, including on empty graphs. The two program hypotheses are `MatchingReplies` for the matching response and `CompactTrims` for the fair cut on the vertices left after pruning. The latter receives regional flags for the pruned set and read-only access to the same tables.

[Network.compile_arcs](../Algorithms/Graph/FairFlow/CompileArcs.lean) recomputes the supply after pruning and constructs the three capacities for the trimming call. Let U consist of the vertices of A that survive pruning. The source and sink terms use root weights on A. The extra hub uses root weights on U. [The restricted scan](../Algorithms/Graph/FairFlow/ActiveWeight.lean) computes these in the original order on A, so [the conversion](../Algorithms/Graph/FairFlow/TrimSpokes.lean) can update all three columns in place. Only entries for U are required by the solver. This costs at most 410 times the regional charge, within the existing workspace. Both the matching response and the final fair-cut response remain program hypotheses.

[Network.compile_cuts](../Algorithms/Graph/FairFlow/CompileCuts.lean) uses the padded cut returned by the trimming solver. [Every selected leaf survives pruning](../Algorithms/Graph/FairFlow/Theory/CandidateCut.lean), so the final flag is the cut flag minus the survivor flag plus one. [The return step](../Algorithms/Graph/FairFlow/ReturnTrim.lean) writes those flags in place and passes the result to the global scatter. The remaining trim contract asks for the source-side leaf flags of the computed fair cut, with zeros outside the surviving set.

[Network.compile_transfers](../Algorithms/Graph/FairFlow/CompileTransfers.lean) separates the matching solver from the [sparse matrix writer](../Algorithms/Graph/FairFlow/LayerWriter.lean). The matching call supplies the computed cut and local shipments. The [update](../Algorithms/Graph/FairFlow/NewLayer.lean) removes cut vertices from the active set, masks the weights and appends one record. For a region of size n with z shipments the record occupies 3(2z+n)+3 cells. The [candidate proof](../Algorithms/Graph/FairFlow/GameCandidate.lean) shows that replaying this record gives the next projection for every sign vector.

[Network.compile_shipments](../Algorithms/Graph/FairFlow/CompileShipments.lean) instantiates that writer with [COO.Diffusion.run](../Algorithms/Matrix/Sparse/Diffusion/Run.lean). It writes the matrix at the history cursor in at most 40n + 94z + 97 instructions. Each transfer contributes to both endpoints. [The regression](../Tests/Matrix/Product/Diffusion.lean) covers parallel transfers, a self-loop and zero mass. The [encoding proof](../Algorithms/Graph/FairFlow/Shipments.lean) identifies all three arrays in regional order. The remaining local routines must produce the matching cut and shipments and the post-pruning trimming cut within the stated time and memory bounds.

[The regional fair solver](../Algorithms/Graph/FairFlow/RegionalSolver.lean) uses the same [proposal](../Algorithms/Graph/FairFlow/Theory/Proposal.lean) in both calls. The [vertex order](../Algorithms/Graph/FairFlow/Theory/NodeOrder.lean) lists the selected leaves, root, source and sink. The [edge order](../Algorithms/Graph/FairFlow/Theory/EdgeOrder.lean) scans source incidences, then the three spoke columns, skipping zero capacities. Only the source incidence emits a loop. Each level keeps all its local rows, including repeated and empty tests. [Coverage](../Algorithms/Graph/FairFlow/Theory/LocalFamilies.lean) transfers the routing guarantee to this family. Solving in these coordinates fixes tie breaking before sampling.

[Regional.graph_cells](../Algorithms/Graph/FairFlow/RegionalStream.lean) identifies the solver's input graph with three length-prefixed arrays produced from that scan. The [terminal and label formulas](../Algorithms/Graph/FairFlow/RegionalLabels.lean) use local vertex indices followed by three consecutive hub indices. Each ordinary row uses the last local occurrence of its global label. [Regional.output](../Algorithms/Graph/FairFlow/RegionalOutput.lean) gives the inverse correspondence for the cut mask and the flow, including the order of parallel edges.

[Regional.run](../Algorithms/Graph/FairFlow/RegionalRun.lean) starts with four [input slices](../Algorithms/Graph/FairFlow/RegionalInput.lean) containing the header, terminal pair, owner rows and graph. [Spill.invoke](../Computation/Algebraic/Spill/Invoke.lean) runs the solver in six caller registers at ten times the scheduled instruction budget. The [workspace](../Algorithms/Matrix/Workspace/Segment.lean) grows linearly with the number of memberships and edges. Under the computed-call guarantee the validator sets the acceptance bit and leaves the leaf mask on page 17 and the edge flow on page 19. The caller retains all memory outside the workspace.

[Regional.fromPayload_spec](../Algorithms/Graph/FairFlow/RegionalPayload.lean) requires just the owner rows and graph arrays in memory. The [setup](../Algorithms/Graph/FairFlow/RegionalSetup.lean) takes the workspace address, a unit word and three counts in registers. It computes the page stride and bit length, fills the 64 slots from a [record template](../Computation/Record/Template.lean), and writes the terminal pair. For k levels and n selected leaves, setup and the final pointer copy add 4·orderDepth(2k(n+3)) + 2204 instructions. The base, stride and leaf and edge counts remain available for decoding.

[Regional.fromArcs_spec](../Algorithms/Graph/FairFlow/FromArcs.lean) builds the owner rows from the selected vertex list and the global pruning tables. [The restriction scan](../Algorithms/Matrix/Indexed/RestrictScan.lean) reads only the selected labels and appends the three singleton hub labels. [The owner writer](../Algorithms/Graph/FairFlow/RegionalOwners.lean) reuses page zero for temporary labels, writes page one, and preserves the graph on page two. The terminal pair replaces the temporary labels before solving. The caller still supplies the local arc arrays, register counts and workspace pointers.

[Regional.fromStream_spec](../Algorithms/Graph/FairFlow/FromStream.lean) accepts interleaved records at the solver base. [Measuring the stream](../Algorithms/Graph/FairFlow/MeasureStream.lean) recovers the arc count from the end pointer. [The sparse converter](../Algorithms/Matrix/Sparse/FromRecords.lean) then writes the three arrays on page two before the solver reuses the record storage. For z arcs the additional work is 21z + 45 instructions. [The ordinary-edge scan](../Algorithms/Graph/FairFlow/EmitOrdinary.lean) uses a table of local vertex indices and visits only the selected adjacency lists. For n selected vertices and d incidences it takes at most 22(n + d) + 2 instructions. Each loop has two incidences and contributes at most one record. [The combined scan](../Algorithms/Graph/FairFlow/EmitArcs.lean) also appends the three spoke columns, in 54a + 23 additional instructions for a parent region of size a. It ignores entries at removed vertices and handles both the matching and trimming layouts. [The stream generator](../Algorithms/Graph/FairFlow/GenerateArcs.lean) builds and restores the local index table in 16n + 21 additional instructions, using the sentinel column already present in the hierarchy.

[Regional.ArcInput.proposal](../Algorithms/Graph/FairFlow/FromAdjacency.lean) connects these scans to the regional solver. Its inputs include the parent and selected vertex lists, the stored adjacency lists, the three capacity columns, and the partition tables. Under the computed-call guarantee, it returns an acceptance bit of one, the compact cut flags and the arc flow in physical order. It preserves memory below the solver base and at or above the partition tables.

[Network.compile_regional](../Algorithms/Graph/FairFlow/CompileRegional.lean) supplies the entire trimming computation. [The trim solver](../Algorithms/Graph/FairFlow/SolveTrim.lean) selects surviving vertices, executes the proposal, and [expands the cut](../Algorithms/Matrix/Indexed/Inflate.lean) with zeros at removed vertices. [The visit certificate](../Algorithms/Graph/FairFlow/TrimProposal.lean) supplies acceptance and the [proposal budget](../Algorithms/Graph/FairFlow/ProposalBudget.lean). The post-pruning solver costs at most (proposalRate b + 103) times (region size + 1).

[Network.compile_matching](../Algorithms/Graph/FairFlow/CompileMatching.lean) also runs the [matching solver](../Algorithms/Graph/FairFlow/SolveMatch.lean) on the full parent region using the same level tables. The [round proof](../Algorithms/Graph/FairFlow/MatchProposal.lean) bounds its cost by (proposalRate b + 93) times (region size + 1). The cut replaces the projection column. The flow stays on page 19 in regional edge order. The [Extracts](../Algorithms/Graph/FairFlow/ExtractMatch.lean) premise asks for a bounded program that reads those arrays and writes the local shipment list.

[Network.compile_forest](../Algorithms/Graph/FairFlow/CompileForest.lean) initializes the empty forest once above the pruning tables. The [initialization proof](../Algorithms/Graph/Congestion/EngineInitialize.lean) covers all regional numberings with the same dimensions. [Extractor.borrow](../Algorithms/Graph/Congestion/EngineCall.lean) runs the sparse extractor on eleven registers. The [address translation](../Computation/Storage/Exchange/Invoke.lean) keeps the protected prefix separate from the output. The [journal](../Computation/Storage/Journal/Invoke.lean) restores that prefix in reverse write order, including repeated writes to the same address. The extraction interface connects the regional arrays to the sparse records consumed and produced by this call.

[Every emitted shipment has positive mass](../Algorithms/Graph/Congestion/Theory/FastExtract.lean). The [support theorem for sparse streams](../Algorithms/Matrix/Sparse/Theory/NonnegativeStream.lean) therefore applies even when several shipments have the same endpoints. [Both endpoints belong to the region](../Algorithms/Graph/FairFlow/UpdateStream.lean), so the matching update uses the entire stream without filtering it. The [address decoder](../Algorithms/Matrix/Sparse/DecodeRecords.lean) recovers local coordinates from strided leaf addresses in 18z + 2 instructions for z entries.

[Regional.finishForest_spec](../Algorithms/Graph/FairFlow/FinishForest.lean) starts with three streams of records for signed edges, targets and supplies. The [header writer](../Algorithms/Graph/Congestion/EngineSeal.lean) translates their end pointers into virtual addresses in 73 instructions. The [regional call](../Algorithms/Graph/FairFlow/UseForest.lean) uses the journal again after rollback as scratch for the [sparse array conversion](../Algorithms/Matrix/Sparse/FromAddresses.lean). For z shipments the conversion takes 39z + 34 instructions, including the address decoder.

[ProposalStart.scan](../Algorithms/Graph/FairFlow/ScanMatch.lean) [reopens the solver arrays](../Algorithms/Graph/FairFlow/ReopenMatch.lean) with the same regional numbering used to emit the graph. For d ordinary edge keys and a selected vertices, [writeForest](../Algorithms/Graph/FairFlow/WriteForest.lean) writes the three streams and recovers their end pointers in at most 35d + 52a + 16 instructions. [ProposalStart.extract](../Algorithms/Graph/FairFlow/ExtractFlow.lean) feeds those streams to the forest. [Traversal.runExtraction](../Algorithms/Graph/FairFlow/RunExtraction.lean) proves the extraction contract for every matching round reached by the controller.

[RawOutput.hierarchy](../Algorithms/Graph/FairFlow/RawHierarchy.lean) starts at a successful sampler exit with one extra register. In 23 instructions the [continuation](../Algorithms/Graph/FairFlow/SampleHierarchy.lean) locates the compact graph and writes the sign-table base, depth and draw size above the sampled words. It then executes the graph setup and hierarchy with the given mask routine. The retained indices and the unit capacity survive. The same tape witnesses both the generated rows and the approximation certificate used after suffix refinement.

[RawOutput.approximator](../Algorithms/Graph/FairFlow/StoredApproximator.lean) continues through in-place refinement. It recovers the row addresses from the weight header and the level count from the depth, adding at most b(24n + 12) + 16 instructions. The temporary table uses the addresses immediately above the rows. The final rows encode (b + 1)n labels. Given the local mask routine, the same success certificate gives approximation quality at most 2⁵⁶b⁷ for every demand on the original graph.

[Network.online_approximator](../Algorithms/Graph/FairFlow/OnlineApprox.lean) combines the sampler and continuation into one flat 25-register program starting at the original graph encoding. The returned word points to the first refined row. The failure bound of 2⁻ᵇ includes timeouts and faults. The [online composition theorem](../Computation/Random/Online/Pipeline.lean) counts random queries even on unsuccessful tapes. The expected count is at most the size of the sign table. The theorem assumes a verified local mask routine, enough temporary addresses and word width for the input, program and workspace.

[Network.compile_approximator](../Algorithms/Graph/FairFlow/ApproxWidth.lean) chooses the word width from the graph input, program size and workspace extent. For local mask price R, the [deadline](../Algorithms/Graph/FairFlow/OnlineCost.lean) is at most (2²⁷b⁴ + 256Rb²)(n + 2m + 1), using the original edge count m. Here R covers the mask routine per unit of regional work, including any preparation it performs. [Network.verified_approximator](../Algorithms/Graph/FairFlow/VerifiedApproximator.lean) instantiates the routine and its price for every network. If every positive-capacity edge is a loop, [loops_approximator](../Algorithms/Graph/FairFlow/ApproxWidth.lean) proves the entire run with an empty mask routine and R = 0. This includes the empty graph.

[Running a complete level](../Algorithms/Graph/Congestion/RunLevel.lean) starts with just the dimensions in registers and the earlier partition rows in memory, plus any data needed for the local decisions. The program generates the root vertex order, runs the controller and installs the new row. This adds at most 31n + 33 instructions to the loop. The exhausted cursors determine the graph size and depth, so the same program can continue at the next row. Memory below the new row and above the declared workspace is preserved.

[The outer loop](../Algorithms/Graph/Congestion/RunHierarchy.lean) uses one extra register to count down the b levels. [Algebraic.play_spec](../Computation/Algebraic/Play.lean) applies the local proof only along the given tape. The result is exactly the b raw rows of `generate`. The loop uses bn + 2(D + 1) + 5n cells plus any extra local scratch. Its bound is b times (the level bound + 3), plus two. This is conditional on a single routine satisfying the local decision contract throughout the run.

[**Computing the suffix refinements**](../Algorithms/Graph/Congestion/Refinement.lean) takes the identity partition followed by the b generated partitions as label arrays. A [right-to-left scan](../Computation/Record/ScanRight.lean) replaces each array with its refinement against the following array. The [pair kernel](../Algorithms/Matrix/Indexed/GroupPairs.lean) names each block by the last vertex with that pair of labels. It reserves n² scratch addresses and writes at most n distinct scratch cells per step. The whole program takes at most b(24n + 12) + 10 instructions through halt. At every prefix it has changed at most b(24n + 12) + 9 cells. Width 2b + 10 suffices. [Renaming blocks](../Algorithms/Graph/Congestion/Theory/Representatives.lean) preserves all demand inequalities, including for empty fibres. [The same certificate](../Algorithms/Graph/FairFlow/Refined.lean) covers sparse evaluation and later restored flow answers with the computed labels.

[**Building the owner table**](../Algorithms/Graph/FairFlow/BuildLevels.lean) runs refinement and then reuses its scratch space to write a blank row followed by all levels in order. The combined bound through halt is b(32n + 24) + 14n + 37 instructions at the same width. [LevelOrder.query_rows](../Algorithms/Graph/FairFlow/LevelOrder.lean) identifies the output cell for cell with the solver input. Since the row order may affect ties, [Certificate.owner_answer](../Algorithms/Graph/FairFlow/OwnerRun.lean) proves fairness directly for this ordering.

[**From partitions to a validated answer**](../Algorithms/Graph/FairFlow/PartitionRun.lean) combines these steps in one execution. Page 0 starts with the terminals, the number of transitions and a scratch pointer, followed by the identity and the generated partitions. Page 2 holds the compact graph. The [preparation pass](../Algorithms/Graph/FairFlow/PrepareLevels.lean) uses the future report area for pair keys and writes the owner table directly to page 1. It preserves the solver header and restoration data. Relative to starting with the owner table, this adds at most b(32n + 24) + 14n + 41 instructions, with the same bound on additional changed cells at every prefix. The run through halt holds for every tape. On the success event, `Certificate.partition_answer` gives validation bit one and the fair cut and flow guarantees. The caller still supplies the partition arrays, compact graph, edge indices, scale and solver settings. The [register header](../Algorithms/Graph/FairFlow/Header.lean) depends only on dimensions and settings. [LevelOrder.rowInput_eq](../Algorithms/Graph/FairFlow/PrepareLevels.lean) proves that this header matches the one specified using the refined tests. Each vertex contributes one membership per level, including when some blocks are empty.

[**Joint guarantee**](../Algorithms/Graph/FairFlow/Execution.lean) uses the same event for the hierarchy trace, sparse applications and [all subsequent flow requests](../Algorithms/Graph/FairFlow/Final.lean). Choose distinct terminals, 0 < ε ≤ 1 and a positive integer Y ≥ 1/ε after sampling. The solver on the normalized graph returns a cut and a flow with acceptance bit one. [Restoring units](../Algorithms/Graph/FairFlow/Theory/Restore.lean) multiplies the flow by μ and inserts zero on deleted edges. This mathematical conversion gives a feasible flow of value q on the input graph and a cut of capacity at most (1+ε)q. The [restoration program](../Algorithms/Graph/FairFlow/Restore.lean) accepts the compact flow, its original indices, the full edge count m and μ. With k retained edges it takes at most 4m + 19k + 31 instructions through halt. It works for any shared ordering of the flow and indices. The [array identities](../Algorithms/Graph/FairFlow/Pages.lean) match the graph page of the solver to the compacted triples, and the reported flow to the restoration input in that same order.

[**One solver execution**](../Algorithms/Graph/FairFlow/RestoredProgram.lean) starts with the solver header, terminals, owner labels and compact graph. After the 32 workspace pages it takes the original edge count, μ and the retained indices. The [report writer](../Algorithms/Matrix/Workspace/Expanded.lean) places the result beyond those inputs, so the full flow can exceed one page. The [owner table](../Algorithms/Graph/FairFlow/Query.lean) starts with a blank level. The program reads the source from the terminal pair and writes its singleton label in eight instructions. The extra time over the compact solver is bounded by 40 + 19k + 4m instructions. For fixed solver settings and hierarchy, changing the two terminals only changes cells 64 and 65 of the initial input. This identity does not require the machine to preserve its scratch pages after a run. On the same success event, `Certificate.restored` gives a validation bit of one, a cut mask and a feasible flow in the original edge order through halt. Producing the hierarchy and placing these inputs in memory remain separate steps.

The [uniform cut controller](../Applications/Cut/Uniform/README.md) needs one fixed family of vertex sets. A balanced demand whose absolute sum on each set is bounded by its boundary capacity must admit a bounded-congestion routing. Each set must also have a level so that a vertex has at most one owner per level. The suffix refinements in §4 provide both properties.

```lean
import Algorithms.Graph.Congestion.Theory.AppendixB
import Algorithms.Graph.Congestion.Theory.Graph
import Algorithms.Graph.Congestion.Theory.Reduction
import Applications.Cut.Uniform.Reference.Theory.Generated
import Algorithms.Graph.Congestion.Apply
import Algorithms.Graph.Congestion.Prepare
import Algorithms.Graph.Congestion.Positive
import Algorithms.Graph.FairFlow.Apply
import Algorithms.Graph.FairFlow.PartitionRun
import Algorithms.Graph.Congestion.InstallLevel
import Algorithms.Graph.Congestion.RunHierarchy
import Algorithms.Graph.Congestion.GraphHierarchy
import Algorithms.Graph.FairFlow.CompileTrim
import Algorithms.Graph.FairFlow.ApproximatorCost
import Algorithms.Graph.FairFlow.ApproximatorShape
import Algorithms.Graph.FairFlow.RegionalLabels
import Algorithms.Graph.FairFlow.RegionalStream
import Algorithms.Graph.FairFlow.RegionalOutput
import Algorithms.Graph.FairFlow.FromStream
import Algorithms.Graph.FairFlow.FromAdjacency
import Algorithms.Graph.FairFlow.BuildProgram
import Applications.Cut.Uniform.Reference.Scheduled
open GraphAlgorithms.Congestion

#check GraphAlgorithms.Graph.congestion_approximator
#check Network.unit_run
#check Network.compact_run
#check Network.setup_run
#check Network.restore_run
#check Network.routes_iff
#check Network.pseudo
#check Network.approximator
#check Network.exists_approximator
#check Network.augmented
#check Network.Ready.compact_family
#check Network.Regional.runs
#check Network.Regional.fair
#check Network.Regional.graph_cells
#check Network.Regional.row_words
#check Network.Regional.output
#check Network.Regional.run
#check Network.Regional.fromPayload_spec
#check Network.Regional.fromArcs_spec
#check Network.Regional.fromStream_spec
#check Network.Fair.core
#check Network.Fair.pad
#check Network.Input.positive_run
#check Network.BoundaryFlow.displayed
#check Network.Fair.original_bounds
#check Network.Fair.original_transit
#check Network.Fair.original_mixing
#check Network.trimming
#check Network.recursive_step
#check Network.Fair.game_matching
#check Network.Strategy.probability
#check Network.bottom_up
#check Network.Input.randomized
#check Network.Input.approximator
#check Network.Controls.fairAlgorithm
#check Network.Input.computed
#check Network.sampled_approximator
#check Network.sampled_evaluates
#check Network.sampled_bits
#check Network.sampled_execution
#check Network.sampled_online
#check Network.sampled_input
#check Network.RawOutput.pages
#check Network.Certificate.solve
#check Network.Certificate.restored
#check Refinement.run
#check Network.Certificate.refined
#check Network.Certificate.refined_answer
#check Network.LevelOrder.run
#check Network.Certificate.owner_answer
#check Network.Balance.layout_header
#check Network.LevelOrder.rowInput_eq
#check Network.leafLabels_root
#check Network.write_level
#check Network.installLevel_spec
#check Network.split_region
#check Network.repack_spec
#check MatrixAlgorithms.Indexed.GroupStream.appendGroup_spec
#check Network.walk_result
#check Network.walk_work
#check Network.walk_stack
#check Network.Traversal.Layout.space
#check Network.Traversal.controller_spec
#check Network.Traversal.measure_spec
#check Network.Traversal.WeightInput.weighs
#check Network.Traversal.weightedHierarchy
#check Network.Traversal.maskedHierarchy
#check Network.Incidences.build_spec
#check Network.Traversal.fromGraph_spec
#check SC.During.indexed
#check Network.Traversal.Reached.draw
#check Network.Traversal.Reached.visit
#check Network.Traversal.LocalMask.fromTable
#check Network.RawOutput.hierarchy
#check Network.RawOutput.approximator
#check Network.StoredApproximator.quality
#check Network.online_approximator
#check Network.compile_approximator
#check Network.compile_game
#check Network.compile_split
#check Network.compile_spokes
#check Network.compile_trim
#check Network.compile_prune
#check Network.compile_arcs
#check Network.compile_cuts
#check Network.compile_transfers
#check Network.compile_shipments
#check Network.compile_regional
#check Network.compile_matching
#check Network.compile_forest
#check Network.Traversal.runExtraction
#check Network.verified_approximator
#check Network.same_approximator
#check Network.approximator_time
#check Network.Traversal.RoundFrame.prune
#check Network.Traversal.WeightInput.buildTables
#check Network.Traversal.TableMask.fromTable
#check Network.Traversal.RoundFrame.split
#check Network.loops_approximator
#check Network.Traversal.shrink_spec
#check Network.Traversal.decideRegion_spec
#check Network.Traversal.level_spec
#check Network.Traversal.hierarchy_spec
#check Network.partition_run
#check Network.Certificate.partition_answer
#check Network.Balance.restored_program
#check Network.Balance.retarget
#check Network.scheduled_le
#check Network.sign_read
#check Network.Input.computed_flow
#check Network.Dimensions.kernels
#check Network.Input.scheduled
#check Network.Balance.makeSeed_spec
#check Network.Balance.makeSigned_spec
#check Network.Balance.assemble_spec
#check Network.Balance.layout_program
#check Network.Balance.route_program
#check Network.Balance.exact_program
#check RAMLib.Weights.Rules.solve
#check RAMLib.Weights.work_le
#check MatrixAlgorithms.COO.system_transpose
#check Network.input_bounded
#check Network.input_general
#check Network.quality_bound
#check Network.Input.provisioned
#check Network.all_tapes_budget
#check Network.Input.projection_run
#check Network.Input.metered
#check Network.Input.evaluates
#check MatrixAlgorithms.COO.groups_transpose
#check Network.Input.nearly_linear
#check Network.Input.metered_flow
#check Network.Extraction.spec
#check Network.Extraction.cost
#check Network.runForest_spec
#check Network.extract_edits
#check GraphAlgorithms.DynamicForest.Legal.edits_le
#check Network.Input.treeEdits
#check Network.pruneScan_spec
#check Network.prune_prepared
#check Network.prepare_levels
#check Network.reply_pack
#check MatrixAlgorithms.Order.quantile_spec
#check MatrixAlgorithms.Indexed.compact_run
#check MatrixAlgorithms.Indexed.Mark.scan_program
#check Network.Input.prune_run
#check SC.charged_of_during
#check Network.Residual.finish
#check Network.Input.maximum_flow
#check MatrixAlgorithms.COO.ofSupport_mul
#check SC.av_play
#check SC.risk_during
#check UniformCut.Work.setup_budget
#check UniformCut.Work.generated
#check UniformCut.RAM.generated
#check UniformCut.RAM.scheduled
#check UniformCut.Work.hierarchy
#check UniformCut.Work.bottomUp
```

## Reading the proofs

| Result | Lean entry point | Argument |
|---|---|---|
| Scalar transshipment | [Flow](../Algorithms/Graph/Congestion/Theory/Flow.lean) | A [least-squares certificate](../Algorithms/Graph/Congestion/Theory/Box.lean) gives a violated cut if no flow meets the divergence intervals. The proof permits real capacities, parallel edges and loops. |
| Theorem 4.1 and Lemma 4.2 | [Hierarchy](../Algorithms/Graph/Congestion/Theory/Hierarchy.lean) | Supply the two conditions of [Step](../Algorithms/Graph/Congestion/Theory/Transfer.lean) at each pair of consecutive levels. The output congestion is at most 16 L² α β. An unfinished hierarchy leaves a residual bounded by the last boundary degree. |
| Claim 5.2 | [decay and closed_of_length](../Algorithms/Graph/Congestion/Theory/Hierarchy.lean) | Boundary degree halves in total. Once it is below the minimum positive capacity, every part is closed. |
| Lemma 5.5 | [Augmented](../Algorithms/Graph/Congestion/Theory/Augmented.lean) | Apply the partial hierarchy to a demand extended by zero. [Contract](../Algorithms/Graph/Congestion/Theory/Contract.lean) routes the residual through the new root. Each of the L restricted partitions has exactly one membership per retained vertex. |
| Fact 5.8 | [Fair](../Algorithms/Graph/Congestion/Theory/Fair.lean) | Sum the signed saturation inequalities. An exact reference fair pair exists by the cut characterization. |
| Theorem 5.10 | [CompactOracle](../Algorithms/Graph/Congestion/Theory/CompactOracle.lean) | Pass the restricted family and the positive-capacity graph to the [scheduled solver](../Algorithms/Graph/FairFlow/Theory/Hierarchy.lean). [Positive](../Algorithms/Graph/Congestion/Positive.lean) also supports a client-supplied solver. |
| Theorem 5.12, original call | [AppendixB](../Algorithms/Graph/Congestion/Theory/AppendixB.lean) | For 0 < ε ≤ 1, any fair answer gives properties (1)–(3). The delivery flow can use vertices of R for transit. [Property (4) can fail](#why-the-trimming-call-changes). |
| Theorem 5.12, routing and bounds with a correction | [Trimming](../Algorithms/Graph/Congestion/Theory/Trimming.lean) | [Source pruning](../Algorithms/Graph/Congestion/Theory/Prune.lean), [modified call](../Algorithms/Graph/Congestion/Theory/TrimCall.lean), [fair-cut estimates](../Algorithms/Graph/Congestion/Theory/TrimFair.lean) and [mixing](../Algorithms/Graph/Congestion/Theory/Absorb.lean) give a trimmed set, boundary delivery and the strengthened mixing bound. |
| Claims 5.14–5.17 and recursion in §5 | [Depth](../Algorithms/Graph/Congestion/Theory/Depth.lean) | [Progress](../Algorithms/Graph/Congestion/Theory/Progress.lean) bounds each child. The [boundary proof](../Algorithms/Graph/Congestion/Theory/Recursion.lean) propagates the call invariant down and the output estimate up. A [trace](../Algorithms/Graph/Congestion/Theory/Cluster.lean) charges arbitrary vertex costs over all visits. |
| Matching rounds in Appendix A | [GameCall](../Algorithms/Graph/Congestion/Theory/GameCall.lean) and [GameCut](../Algorithms/Graph/Congestion/Theory/GameCut.lean) | [Decompose](../Algorithms/Graph/Congestion/Theory/Decompose.lean) splits signed flow by source. The game uses [sparse extraction](../Algorithms/Graph/Congestion/Theory/Sparse.lean) directly on the fair flow. [Removing a path](../Algorithms/Graph/Congestion/Theory/Peel.lean) exhausts a source, a sink or an edge. The number of nonzero matches is at most the sum of the vertex and live edge counts in the region. The matching satisfies all cut bounds simultaneously. A [weighted median](../Algorithms/Graph/Congestion/Theory/Median.lean) gives a separated split even in the presence of ties. |

[Graph.network](../Algorithms/Graph/Congestion/Theory/Graph.lean) views the existing indexed graph as a network. It identifies divergence with transposed incidence and boundary weight with `Cut.capacity`. The orientation convention in both graph models is outgoing minus incoming. A partition is a function assigning vertex labels. Empty fibres have zero demand and capacity. A zero boundary forces zero aggregate demand, so [spread](../Algorithms/Graph/Congestion/Theory/Partition.lean) works even when the chosen denominator is zero. The signed proof of §4 deletes inter-part edges of a transshipment and charges the lost divergence to the boundary degrees. This avoids path decomposition.

## Randomized construction

For the rescaled network, take b positive with 4|V|³ ≤ 2ᵇ and twice total capacity strictly below 2ᵇ. Every stored edge must have capacity at least one. This formulation permits parallel edges and charges for their total capacity. [Parameters](../Algorithms/Graph/Congestion/Theory/Parameters.lean) supplies b = 2 + 3(1 + ⌊log₂(nW)⌋) when m ≤ n² and capacities are in [1,W]. The general bound uses the bit length of 4n³ + 2mW. Disconnected inputs can end with several closed components.

* [Strategy.probability](../Algorithms/Graph/Congestion/Theory/Success.lean) bounds the probability of a failed game by 2⁻ᶜ after 6144b(3b+c) rounds. The projection uses independent signs. [Pairwise variance](../Algorithms/Graph/Congestion/Theory/Variance.lean) pays separately for removed vertices and surviving matches. The [exponential moment](../Foundations/Probability/SignMoments.lean) controls [distortion](../Algorithms/Graph/Congestion/Theory/Distortion.lean) even when the matching depends on the projection. [Transport](../Algorithms/Graph/Congestion/Theory/Transport.lean) deduces mixing directly from small variance and the cuts crossed by the matchings.
* [Trial](../Algorithms/Graph/Congestion/Theory/Trial.lean) recurses on both sides if both shrink, and otherwise finalizes the larger side. A constant stopping threshold of one twelfth of the initial mass gives a stronger balance guarantee than 1/(6T) for T ≥ 2. The matching tolerance still uses T. Trimming uses ε = 1/8 and the recursion depth is 72b. This separates the balance and round parameters in [Progress](../Algorithms/Graph/Congestion/Theory/Progress.lean).
* Claim 5.13 assumes disjointness of parent regions which finalize parts. A descendant of such a region may itself finalize another part. [Cluster.mix](../Algorithms/Graph/Congestion/Theory/Cluster.lean) charges simultaneous mixing once per depth. With φ = 1/(192·72b), α is O(b⁴) and β is O(b) when c is linear in b.
* [Input.randomized](../Algorithms/Graph/Congestion/Theory/Randomized.lean) uses fresh tapes per level and depth. The [conditional union bound](../Foundations/Probability/Risk.lean) allows sibling calls to share a tape. With c = 7+3b+k the failure probability is at most 2⁻ᵏ. Setting k = b gives [quality](../Algorithms/Graph/Congestion/Theory/Bounds.lean) at most 2⁵⁶ b⁷ for b+1 levels.
* [Work.generated](../Applications/Cut/Uniform/Reference/Theory/Generated.lean) instantiates the construction on the clipped integer graph. The outer bound covers preparation and the inner CertifiedRun covers the controller, conditional on successful preparation. For w = bits n, per-record prices F and H as defined below, and any extra exponent p ≥ 0, [setup_budget](../Applications/Cut/Uniform/Reference/Theory/Setup.lean) charges all visits to the controller setup budget (n+m)w^(p+96). It assumes F+H ≤ w^(p+32) and remaining setup at most (n+m)w^(p+95). The exponent offset absorbs constants even for two vertices. The round bound is 5(w^(p+96))³.
* [RAM.generated](../Applications/Cut/Uniform/Reference/Generated.lean) averages the controller failure probability over the finite hierarchy tape. The combined bound 2⁻ᵇ + n⁻ᶜ includes a timeout or failure of either approximation inequality on the original graph. On a single event of probability at least 1 − 2⁻ᵇ, the controller failure probability is at most n⁻ᶜ and [SetupCovered](../Applications/Cut/Uniform/Reference/Generated.lean) supplies the construction trace within the setup budget for any admissible prices. A controller exists even on a failed preparation tape. The policy selection uses classical choice. The existing RAM program checks the final comparison with the fallback.

* [RAM.scheduled](../Applications/Cut/Uniform/Reference/Scheduled.lean) specializes that theorem to the computed fair routine and the word RAM generator. For w = bits(n) and b = 12w the measured fair price is at most w⁷⁴². Taking p ≥ 711 allows an additional local price up to w^(p+31) within the hierarchy price w^(p+32). This sufficient exponent is deliberately coarse. The construction estimate still includes the local price, and a total controller estimate also needs the remaining setup and adaptive SDD solve costs.

The high-probability event in [Estimate](../Algorithms/Graph/Congestion/Theory/Estimate.lean) gives a *single* family with exactly (b+1)n memberships. For every demand and every r ≥ 0, routing with congestion r implies that each block imbalance is at most r times its cut capacity. Those inequalities in turn imply routing with congestion r times the quality. The proof also treats r = 0. [This client](../Tests/Graph/Congestion.lean) uses the result to obtain an approximate maximum flow on a unit edge.

## Applying the approximator

[Input.evaluates](../Algorithms/Graph/Congestion/Apply.lean) verifies applications to arbitrary demand vectors and applications of the transpose. The [matrix](../Algorithms/Graph/Congestion/Theory/Operator.lean) has one entry per vertex per level, including duplicate levels. A positive-capacity row divides the signed demand by the block boundary. A zero-capacity row returns the unscaled sum and requires it to vanish. This rejects unbalanced component demands even when the rest of the graph is disconnected.

[COO.groups](../Algorithms/Matrix/Sparse/Theory/Groups.lean) implements this pattern for arbitrary label maps and row weights. Given the corresponding encoded table and vector, the project’s COO program takes 20z + 25 instructions forward and 4n + 16z + 25 on the transposed table, including halt. Here z = (b+1)n. Both calls fit when w ≥ 8 and 4z + n + 6 < 2ʷ. Preparing the tables is separate.

**Building and querying in one execution.** [Queries.verified](../Algorithms/Graph/Queries/Run.lean)
takes the ordinary graph encoding followed by the request vectors. The graph shape,
live edge count, b and list of directions select the program. The entries of the
graph and vectors arrive at runtime. One event of failure probability at most
2⁻ᵇ covers halt, the approximation for all demands and every returned product.
[Queries.meets](../Algorithms/Graph/Queries/Run.lean) lets a client reason about
the actual answers without opening the machine proof. The [adjoint example](../Examples/Queries.lean)
uses this to relate two answers and derive a routing guarantee.

Write k = b + 1 for the number of levels and I for the total number of input
vector entries. Add the following bounds to one construction deadline.

| Work | Additional instructions |
| --- | ---: |
| Save the original edges and vectors before sampling | 20m + 7I + 13 |
| Compute all boundary weights and return the output address | k(19n + 22m + 27) + 1 |
| Each forward product, n inputs to kn outputs | k(25n + 22) |
| Each transpose product, kn inputs to n outputs | 4n + 8 + k(29n + 24) |

The [conversion](../Algorithms/Graph/Queries/Convert.lean) scans the saved edges once
per level, in original capacity units. It keeps the kn owner labels in place and
reuses the sign buffer for kn factors and one temporary cell. A closed block
retains its signed imbalance, which the feasibility test requires to be zero.
The [products](../Algorithms/Graph/Queries/Products.lean) are stored consecutively,
with levels in order and vertices in the graph enumeration. Two n-cell temporary
vectors suffice for every transpose. The address calculation includes the saved
3m edge cells, I input cells, all outputs and these temporaries. The all-prefix
workspace bound across the main machine and bit sampler is the deadline plus
nine changed cells. The expected bit budget is unchanged.

An empty schedule leaves a callable operator. [Served.more](../Algorithms/Graph/Queries/Products.lean)
charges only for another deterministic batch when its input is already in memory
and there is space to preserve the earlier answers. For example, the
[reuse test](../Tests/Graph/Queries.lean) feeds Rᵀy directly into R for the
price of one forward product. A caller introducing new vectors must pay to
put them there. The scheduled run itself takes all vectors at startup.

## Computing a fair cut and flow

[Controls.fairAlgorithm](../Algorithms/Graph/FairFlow/Theory/Schedule.lean) takes distinct terminals, a test family controlling balanced demands at congestion K, an upper bound X on K, a bound Y on inverse accuracy and a capacity parameter L. Each capacity times 2ᴸ must cover twice the total capacity. [Ratios](../Algorithms/Graph/FairFlow/Theory/Ratios.lean) proves this with L = 7b+66 on every positive graph sent to the solver. Empty edge sets are allowed.

The solver adapts the deficit argument of [Li, Nanongkai, Panigrahi and Saranurak](https://arxiv.org/abs/2203.00751). It uses one family on the input network throughout.

1. [Start](../Algorithms/Graph/FairFlow/Theory/Seed.lean) with the cheapest separating test or the singleton source. Discount the capacities across this cut by a factor r. Keep a bound D on how much cheaper any separating cut can be in the discounted graph.
2. [Probe](../Algorithms/Graph/FairFlow/Theory/Game.lean) for a flow that almost saturates the discounted cut and has small imbalance on every test. [Multiplicative weights](../Foundations/Optimization/Weights.lean) uses both signs of each test. A [fractional knapsack](../Algorithms/Matrix/Order/Theory/Fractional.lean) response spends a limited budget on reversing crossing flow. When the response fails, a [signed prefix scan](../Algorithms/Matrix/Order/Theory/Prefix.lean) finds a cheaper separating cut.
3. [Refine](../Algorithms/Graph/FairFlow/Theory/Stage.lean) by reducing D to 3D/4 and lowering r slightly. A final probe with budget D must succeed. [Residual reduction](../Algorithms/Graph/FairFlow/Theory/Boost.lean) uses repeated balance games followed by one [reverse forest traversal](../Algorithms/Graph/FairFlow/Theory/TreeCost.lean) for exact conservation. The [returned flow](../Algorithms/Graph/FairFlow/Theory/Solve.lean) is feasible and witnesses fairness on every crossing edge.

[ComputedCall](../Algorithms/Graph/FairFlow/Theory/Hierarchy.lean) records that the compact answer passed a finite check and the routine returned its padded value. The interface allows arbitrary inputs including exact requests, so it retains a classical reference branch. [Input.computed](../Algorithms/Graph/FairFlow/Theory/Generate.lean) proves that no such fallback occurs on the certified event. [Input.computed_flow](../Algorithms/Graph/FairFlow/Theory/Generate.lean) applies the same algorithm on the original graph. For 0 < ε ≤ 1 and Y ≥ 1/ε it produces a feasible flow, its value and a separating cut within a factor 1+ε. This gives a polynomial dependence on Y. The sharper inverse-linear dependence in the §6 solver contract remains separate.

## Work and external results

* [Network.approximator_time](../Algorithms/Graph/FairFlow/ApproximatorCost.lean) bounds the full online run. The proof reuses the [power bound library](../Foundations/Arithmetic/PowerBound.lean) to combine the fair solver, shipment extraction, repeated rounds and initialization. The regional price R is at most 2⁵⁵¹ b⁴⁹. Substitution into the [controller bound](../Algorithms/Graph/FairFlow/OnlineCost.lean) gives 2⁵⁶⁰ b⁵¹(n + 2m + 1). When positive capacities have polynomially bounded ratio, b is logarithmic in the graph size. This is an exact real operation count. [Regression tests](../Tests/Graph/FairFlow.lean) cover an empty network, parallel edges, a loop, an isolated vertex and zero or fractional capacities.

* [Input.scheduled](../Algorithms/Graph/FairFlow/Construction.lean) uses an explicit polynomial F = [scheduledRate b](../Algorithms/Graph/FairFlow/Theory/Fee.lean). [The degree bound](../Algorithms/Graph/FairFlow/Theory/Growth.lean) gives F ≤ 2⁵¹² b⁴⁶ when b ≥ 1. The bound is 2⁵⁷(F+H+1)b⁶(n+2m). The [meter](../Algorithms/Graph/FairFlow/Theory/Bill.lean) counts comparisons and scans alongside sparse kernel instructions and the [measured forest runs](../Algorithms/Graph/Congestion/MatchingRun.lean). The [probe budget](../Algorithms/Graph/FairFlow/Theory/ProbeCost.lean) covers all rounds even on an early exit. [BalanceRuns](../Algorithms/Graph/FairFlow/Kernels.lean) checks exact real-RAM instruction counts from encoded inputs for the incidence and test matrices in both directions, including halt. Width 2b+10 suffices for addressing these calls and the projection kernels. This width gives no bound on real-number precision. This modular accounting charges H for local preparation and representation. The [compiled program](../Algorithms/Graph/FairFlow/VerifiedApproximator.lean) includes the instructions for both.

* [MeasuredVisit](../Algorithms/Graph/FairFlow/Construction.lean) includes a scheduled execution on the actual regional graph and rows. For a prefix of length ℓ and original instance bound N, [the regional bound](../Algorithms/Graph/FairFlow/Theory/LocalLevels.lean) is N + 3(ℓ+1). The [pricing proof](../Algorithms/Graph/Congestion/Theory/Pricing.lean) uses positive regional weight and ℓ ≤ b to show ℓ+1 ≤ N. A factor of four in F therefore covers the additional hub rows, including a trimming call with no surviving leaves.

* [Balance.layout_program](../Algorithms/Graph/FairFlow/BuildProgram.lean) runs the scheduled solver from [three pages](../Algorithms/Graph/FairFlow/BuildInput.lean). The 64-cell header gives dimensions, addresses and solver parameters, including the signed entry count. Pages 0, 1 and 2 hold the two terminal indices, owner arrays and compact graph respectively. The solver [builds the seed matrix](../Algorithms/Graph/FairFlow/BuildSeed.lean) on page 5 by scanning the owner labels. For ℓ levels and n vertices this takes at most 26 + 3ℓ(10n + 7) instructions. The extra singleton appears only in the seed matrix, so its entry count is half the signed count plus one.

  [Balance.assemble_spec](../Algorithms/Graph/FairFlow/BuildProgram.lean) also accepts the three [resident page prefixes](../Algorithms/Graph/FairFlow/BuildLoaded.lean) and initialized registers. This entry point skips the loader. It places no requirements on the padding or on the initial contents of scratch pages. On return, every cell at or above 64 + 32 times the page stride retains its initial value. A controller can store the original edge numbers and capacity scale there across a solve.

  [BuildSigned](../Algorithms/Graph/FairFlow/BuildSigned.lean) reads the seed page to produce the signed matrix on page 3 and the cost indices on workspace page 8. The [two writers](../Algorithms/Matrix/Indexed/PairTable.lean) and their workspace calls take at most 72k + 40 instructions for k seed entries. For seed row r > 0, [rows](../Algorithms/Graph/FairFlow/Theory/RowOrder.lean) 2(r − 1) and 2(r − 1) + 1 hold the negative and positive signs. [Both use the cost of row r](../Algorithms/Graph/FairFlow/PairPattern.lean). All scans are included in the solver bound.

  [TestLevels](../Algorithms/Graph/FairFlow/Theory/TestLevels.lean) assigns each distinct part to one level, with separate levels for hubs and the extra singleton. The [sparse page interface](../Algorithms/Matrix/Workspace/Sparse.lean) allows the seed entries in any order. The two arrays for signed entries and their seed rows may also use any common permutation. [Test preparation](../Algorithms/Graph/FairFlow/BuildTests.lean) pairs each entry with the same divisor under that permutation. The [boundary kernel](../Algorithms/Matrix/Indexed/BoundaryProgram.lean) reads each edge once per level and charges both owners exactly when they differ. Missing owners use a scratch cell. Its standalone cost is 15 + ℓ(22m+6) instructions for ℓ levels and m edges. The same kernel computes final hierarchy capacities.

  [BuildForest](../Algorithms/Graph/FairFlow/BuildForest.lean) fills the directory, stack, restart records and both directed records of each edge. The two orientations use consecutive indices in the [shared numbering](../Foundations/Sequence/Numbering.lean), so a single forward scan produces them in traversal order. Two indexed writes into a zero vector install the terminal demand. These steps take at most 66 + 38n + 41m instructions, including all pointer calculations.

  [BuildEdges](../Algorithms/Graph/FairFlow/BuildEdges.lean) starts from three length-prefixed arrays of sources, destinations and capacities on page 2. It fills the boundary stream and capacity vector on workspace pages 6 and 4 in at most 16 + 22m instructions. Both [incidence operations](../Algorithms/Graph/FairFlow/EdgeTable.lean) reuse page 2 directly, including for loops and parallel edges.

  [BuildTests](../Algorithms/Graph/FairFlow/BuildTests.lean) reuses page 0 after the terminal demand is built. It [clears the totals and a scratch cell](../Algorithms/Matrix/Workspace/Boundary.lean) before computing the seed costs in order. A [gather](../Algorithms/Matrix/Workspace/Gather.lean) supplies the denominator of every signed entry. [Checked division](../Algorithms/Matrix/Workspace/Payload.lean) updates the shared table in place, assigning zero to zero-boundary entries. The [sparse operator](../Algorithms/Matrix/Operator/Adjoint.lean) selects the two index registers during setup. This gives a transpose multiplication in 4m + 16z + 15 kernel instructions for m output rows and z entries. The seed and test matrices each occupy one page. Given the dimensions below and the [owner bound](../Algorithms/Graph/FairFlow/Construction.lean), the input fits in 100N cells. Time is at most `(buildRate b + solverRate w T L M) * N` through halt, and changed memory is bounded by `(buildRate b + 6400 + 76*w) * N` at every prefix. The schedule uses w = 2b+10 and address width w+6.

* [Balance.fair_program](../Algorithms/Graph/FairFlow/FairProgram.lean) loads [seventeen pages](../Algorithms/Graph/FairFlow/FairInput.lean), selects the cheapest seed with the prescribed tie order, runs every refinement, performs the final probe and corrects the flow. Zero total capacity takes a shorter branch. The program [checks its answer](../Algorithms/Graph/FairFlow/Validate.lean) and returns an acceptance bit, the cut mask and the edge flow in one slice. For distinct terminals and positive precision parameter δ the bit agrees with `accepts` even outside the success event. [ScheduledRun](../Algorithms/Graph/FairFlow/Construction.lean) uses the parameters of `propose` and the actual compact network at every prepared visit. [ComputedCall](../Algorithms/Graph/FairFlow/Theory/Hierarchy.lean) gives acceptance on the certified calls.

  Let N bound the numbers of vertices, edges, rows and memberships. For w ≥ 8 and 16N < 2ʷ the address width is w+6. The input occupies at most 268N cells, including the test and seed tables and the seed costs. The [instruction count](../Algorithms/Graph/FairFlow/Theory/SolverCost.lean) through halt is bounded by `solverRate w T L M * N`. At most (6400+76w)N memory cells have changed at any instruction, independently of the three loop counts.

* [Balance.probeGame_spec](../Algorithms/Graph/FairFlow/Probe.lean) runs a complete probe on resident matrices, capacities, a terminal vector, a cut mask and scalar parameters. The discount factor must be nonnegative and the budget positive. The program computes crossing weights, anchors prices, [allocates the budget](../Algorithms/Matrix/Workspace/Allocate.lean) with a common fraction at ties and scores the trade. A nonpositive score updates both weights and the average. A positive score produces a [dual cut](../Algorithms/Graph/FairFlow/Dual.lean) and [jumps to the end](../Computation/RAM/Nested.lean). The [signed sweep](../Algorithms/Matrix/Workspace/Sweep.lean) tests only complete levels. [Tie independence](../Algorithms/Matrix/Order/Theory/Cutoff.lean) makes the result agree with the mathematical algorithm for every sorted permutation. For a monitored cut, discount at most one and positive T, [probe_spec](../Algorithms/Graph/FairFlow/Theory/Game.lean) gives the improvement or flow guarantees. The instruction bound includes both sorts and the memory bound is independent of the number of rounds.

* [Balance.exact_program](../Algorithms/Graph/FairFlow/RepairProgram.lean) runs the full correction from the game inputs, a scale κ and its inverse, both orientations of each edge and an initialization template. Each iteration writes twice the residual back into the demand page and halves the coefficient of the next flow. The [last pass](../Algorithms/Graph/FairFlow/ForestWalk.lean) builds linked adjacency lists, discovers the spanning forest and [transfers](../Algorithms/Matrix/Workspace/Transfers.lean) balances to parents. For κ > 0 and a demand routable at congestion κ, the returned vector has exactly that divergence and congestion at most 3κ, provided the tests control congestion with quality K, T ≥ 4K is positive and each capacity times 2ᴸ covers twice the total capacity. The input uses at most 256N cells and at most 1760N cells change at any prefix, regardless of both iteration counts. [The correction cost](../Algorithms/Graph/FairFlow/Theory/RepairCost.lean) includes [building the lists](../Algorithms/Structures/Traversal/LinkScan.lean) at 30 instructions per orientation plus two, [search](../Algorithms/Structures/Traversal/DiscoveryLoop.lean) at up to 36 instructions per vertex and orientation plus two, the reverse pass and halt. The [fair solver bill](../Algorithms/Graph/FairFlow/Theory/Bill.lean) uses this cost once.

* [Balance.route_program](../Algorithms/Graph/FairFlow/PassProgram.lean) verifies one entire residual game used in [boost](../Algorithms/Graph/FairFlow/Theory/Boost.lean). Supply the edge array, the sparse test matrix, the capacities, a demand and a parameter header. With N bounding each of the vertex, edge, row and membership counts, the encoded input has at most 136N cells. One RAM program computes all responses, residuals, normalized gains, weight updates and running averages. A feasible demand at congestion one and T > 0 give a capacity-feasible average with test residual at most 2/T times each cut. [The bill](../Algorithms/Graph/FairFlow/Theory/PassCost.lean) includes the input loader, initialization, all iterations and halt. The fixed overhead is at most 161N instructions and each round costs at most 338N. Width 2b+16 suffices in the construction. The exact real counter never serves as an address. The [loop proof](../Computation/RAM/Counted.lean) bounds changed memory at every instruction by 944N cells, independently of the number of rounds.

* The paper invokes an external fair-cut algorithm in Theorem 5.9. [FairRoutine](../Algorithms/Graph/Congestion/Theory/Routine.lean) also permits replacing the scheduled solver. The default mathematical instance uses max-flow/min-cut. [Provision](../Algorithms/Graph/Congestion/Theory/Provision.lean) uses [SC.During](../Foundations/Probability/Risk.lean) to check [the oracle requirements](../Algorithms/Graph/Congestion/Theory/Oracle.lean) at the actual prefix for every visited region on a successful tape. For c = 7 + 4b the input quality is at most 2¹³⁰ b¹² and the reciprocal game tolerance at most 2³⁸ b⁴.
* [Input.positive_run](../Algorithms/Graph/Congestion/Positive.lean) specializes the cost theorem to a solver operating on a [compact instance](../Algorithms/Graph/Congestion/Theory/CompactOracle.lean). The graph has exactly |A|+3 vertices and only positive-capacity edges. [Fair.core and Fair.pad](../Algorithms/Graph/Congestion/Theory/Core.lean) transfer fair answers in both directions. The family includes the three singleton centers and all nonempty restricted blocks, with duplicates removed. Its membership count is at most L|A|+3. [Ready.compact_family](../Algorithms/Graph/Congestion/Theory/CompactOracle.lean) proves the congestion guarantee for every balanced demand passing these tests. The solver price depends on this membership count plus the actual number of edges. Constructing the representation is part of local preparation.
* The [implicit matrix](../Algorithms/Graph/Congestion/Theory/Implicit.lean) has a support-based representation. The [streaming construction](../Algorithms/Graph/Congestion/Theory/StreamLayer.lean) used by the history proof takes the actual sparse sends. Two scatters compute outgoing and incoming mass, including duplicate coordinates. It emits one diagonal entry per local vertex and two entries per send. [COO.ofStream](../Algorithms/Matrix/Sparse/Theory/Stream.lean) restricts the list to local coordinates. The resulting operator has at most 3|A| + 2mₐ entries, where mₐ counts positive induced edges. [Strategy.history](../Algorithms/Graph/Congestion/Theory/History.lean) represents a new projection by applying earlier operators to a fresh sign vector. [Layer.run](../Algorithms/Graph/Congestion/Projection.lean) checks one call to the existing COO program through halt in 4|A| + 16z + 25 instructions for z stored entries. [Input.projection_run](../Algorithms/Graph/Congestion/Game.lean) bounds all such calls in a game at a sufficient logarithmic word width. [Play.append_run](../Algorithms/Graph/Congestion/BuildLayer.lean) checks both [weighted scatters](../Algorithms/Matrix/Indexed/Stream.lean) when adding a layer. They cost at most 8|A| + 22s + 36 instructions for s sends. Each tape starts with the empty stack and each subsequent round uses the stack produced by the preceding round. The bound uses the fact that round i, numbered from zero, has at most i earlier layers. Each kernel starts in a fresh encoded state. Filtering local records, assigning compact indices, emitting the coordinate list and preparing kernel inputs are outside these counts.
* [Order.quantile](../Algorithms/Matrix/Order/Theory/Weighted.lean) uses the [measured merge sort](../Algorithms/Matrix/Order/Theory/Measured.lean) shared with the uniform cut sweep. It stops scanning as soon as the cumulative weight reaches the target. The [split](../Algorithms/Graph/Congestion/Theory/Median.lean) takes the strict side with greater second moment about the weighted median. This mathematical reference charges at most r(⌊log₂ r⌋+5) comparisons and record visits on r active vertices. [Tournament.split_program](../Algorithms/Matrix/Order/WeightedSplit.lean) reads the weights and projected keys and returns a zero-one mask in at most 44 + 97r + 19r⌊log₂ r⌋ instructions through halt. [Order.reach_quantile](../Algorithms/Matrix/Order/Theory/Weighted.lean) allows the tournament to resolve ties in any order. The [mask proof](../Algorithms/Graph/Congestion/Split.lean) and [regression](../Tests/Matrix/Scan.lean) cover equal moments, tied keys and zero weights. [Input.scan_run](../Algorithms/Graph/Congestion/SplitRounds.lean) charges the measured time of each active split. [reply_pack](../Algorithms/Graph/Congestion/Game.lean) shows that the projected values stored by the kernel suffice to determine both the reply and the forest charge.
* [LocalPrune](../Algorithms/Graph/Congestion/Theory/LocalPrune.lean) proves that one scatter of the original regional supplies and one pass over the vertices per level give exactly the pruned set. Both uniform cut and the approximator use the [same accumulator](../Algorithms/Matrix/Sparse/Theory/Scatter.lean). [Indexed.compact_run](../Algorithms/Matrix/Indexed/Compact.lean) checks the scatter from encoded inputs through halt in 4d + 11r + 18 instructions for r vertices and d distinct labels. It includes clearing the destination vector.
* [Input.prune_run](../Algorithms/Graph/Congestion/Prune.lean) checks one [RAM program](../Algorithms/Matrix/Indexed/MarkProgram.lean) that starts with the sampled mask and returns the mask for the trimming call. Each [variable-length record](../Computation/Record/VariableFold.lean) gives the compact labels and capacities of one level. The program clears a shared scratch vector, accumulates supplies and sets flags only for strict violations. A level with d labels over r vertices costs 19 + 27r + 4d instructions. Initialization, the last loop test and halt cost 14 in total. [Input.scan_run](../Algorithms/Graph/Congestion/SplitRounds.lean) charges this execution once per visit.
* [Preparation](../Algorithms/Graph/Congestion/Theory/Preparation.lean) derives regional root weights and trimming supplies from incidence streams and block capacities from two degree tables and a scatter by label. [prepare_levels](../Algorithms/Graph/Congestion/Prepare.lean) charges at most 15(n+2m)+54 accumulation instructions per level from those encoded streams. Regional degree accumulation costs at most 15 times the region size plus 36. These estimates help justify part of the local preparation price. Assigning compact indices, building the streams and combining the results remain outside the kernels.
* [Forest](../Algorithms/Graph/Congestion/Theory/Forest.lean) maintains a forest of signed flow edges directed toward roots. From a source follow its tree to the root. If it has sink capacity, send the bottleneck along the path. Otherwise link to another tree or [cancel a cycle](../Algorithms/Graph/Congestion/Theory/Cancel.lean). Cut exhausted tree edges. [Extraction.cost](../Algorithms/Graph/Congestion/Theory/Extraction.lean) counts one phase plus each cut. From an empty forest the bound is the number of live sources and sinks plus three times the number of live edges. [Extraction.spec](../Algorithms/Graph/Congestion/Theory/Sparse.lean) proves the row, column, cut and sparsity bounds for every legal trace. The reference [runForest](../Algorithms/Graph/Congestion/Theory/RunForest.lean) computes the matching by choosing the first available source and the first available outgoing edge. It records every root query, link and cut.
* [Preferred paths](../Algorithms/Graph/DynamicForest/Theory/Events.lean) count one edit per event plus one per changed preferred child. A missed heavy child carries a unit of credit. [Exposing a path](../Algorithms/Graph/DynamicForest/Theory/Access.lean) releases this credit, except at the initial vertex and edges where the subtree size doubles. [Linking or cutting](../Algorithms/Graph/DynamicForest/Theory/Splice.lean) after exposing the parent needs at most b extra credits for n < 2ᵇ. [Replay](../Algorithms/Graph/DynamicForest/Theory/Replay.lean) and [indexed_queries](../Algorithms/Graph/Congestion/Theory/PathIndex.lean) check all root answers against the reference topology trace. [Exposure](../Algorithms/Graph/DynamicForest/Theory/Expose.lean) splits once at the starting vertex. Each subsequent splice fixes one preferred-child disagreement at the next parent.
* The controller's [gameExtraction](../Algorithms/Graph/Congestion/Theory/GameCall.lean) uses [fastExtract](../Algorithms/Graph/Congestion/Theory/FastExtract.lean) on the scaled restriction of the actual fair flow. It groups unlinked edges into [stacks by tail](../Algorithms/Graph/Congestion/Theory/Pool.lean), takes the next source from a list and follows the indexed paths below. Each send emits one sparse transfer. Each send exhausts a source, a sink or an edge. The number of transfers is at most the initial number of live sources, sinks and edges combined. [Input.treeEdits](../Algorithms/Graph/Congestion/Theory/PathCosts.lean) bounds the actual indexed splices by 4(1+3b) times the charged phases and cuts on the same tape. [VisitRun](../Algorithms/Graph/Congestion/Charges.lean) includes this certificate. [Input.extract_runs](../Algorithms/Graph/Congestion/MatchingRun.lean) checks the program output against the actual reply and charges the measured instructions through halt for every active round, with zero cost after stopping. Preparing the sparse input and the initial workspace and packing the output for the averaging operators remain separate costs.
* [Balanced sequences](../Foundations/Sequence/Tree.lean) store path vertices with their weights. A lazy shift preserves the winning vertex of the cached minimum, even for ties. The [parent table](../Foundations/Sequence/Guide.lean) uses that vertex and the subtree height as the address. For paths with distinct vertices and length below 2ᵇ, lookup takes at most b parent reads and returns the root address and exact position. [Joining and splitting](../Foundations/Sequence/Table.lean) emit at most 4(b+2)+1 and 4(1+b(2(b+2)+1))+2 parent writes respectively. The proofs cover earlier entries on disjoint paths and both output fragments, including empty fragments. [Frontier installation](../Algorithms/Structures/Sequence/PathInstall.lean) applies an encoded log of m writes in 12m+2 instructions. [Lookup](../Algorithms/Structures/Sequence/PathLookup.lean) takes 7(h+1)+2 instructions at height h. [A combined run](../Algorithms/Structures/Sequence/PathQuery.lean) reads the query from the next cell and preserves the memory outside the table. These costs assume the triples are already available in memory.
* [Branch construction](../Algorithms/Structures/Sequence/Branches.lean) starts with pointers to two or three stored child trees of equal height. It reads their counts and minima, chooses the leftmost minimum, writes the new branch, generates the parent edits and installs the updated index in 98 or 130 instructions. [Storage](../Algorithms/Structures/Sequence/PathMemory.lean) uses six cells per node, two per parent entry and a reusable log buffer. The layout fits 2b+10 bits for at most 2ᵇ labels. [Lazy addition](../Algorithms/Structures/Sequence/PathShift.lean) updates the minimum and pending adjustment in ten instructions, leaving all descendant cells alone. [Opening a branch](../Algorithms/Structures/Sequence/OpenNode.lean) reads its children and propagates the adjustment in 39 or 49 instructions. [Index.Valid.exposed_root](../Algorithms/Graph/DynamicForest/PathRoot.lean) uses the parent table and a rightmost descent to find the forest root from a vertex pointer in at most 28b+6 instructions. The exposed path must already be stored. [Spine.join_spec](../Algorithms/Structures/Sequence/SpineJoin.lean) joins two nonempty disjoint paths from their root pointers. It recovers their heights, descends the taller tree and rebuilds it in at most 275b instructions using 2b stack cells. The returned tree agrees with the pure join, has a valid index, and preserves paths on disjoint keys. [Unwind.Trace.execute](../Computation/Program/Unwind.lean) checks the two loops together. [PathCut.splitPath_spec](../Algorithms/Structures/Sequence/PathSplit.lean) splits a stored path at any valid rank in at most 800b²+4 instructions using 4b stack cells, including empty outputs. The [regression](../Tests/Foundations/Branches.lean) splits the result of an unequal-height join and checks the cleared parent and offset in memory. [Live.splice_run](../Algorithms/Structures/Sequence/ShelfSplice.lean) connects lookup, split and join to the shared shelf. [root_program](../Algorithms/Graph/DynamicForest/PathProgram.lean) starts from the leaf address in a stored forest and exposes the entire path before halting with its root address. Each splice costs at most 800b² + 282b + 25 instructions. The loop follows the forest parent array after each splice. [Iterations.check](../Computation/RAM/Iterations.lean) uses the Kyng–Sachdeva checkpoint framework to bound the changed cells at every instruction. The flat program needs at least 14 bits for its program counter.
* [Machine.replay_spec](../Algorithms/Graph/DynamicForest/PathReplay.lean) handles root queries, links and cuts starting with singleton preferred paths. One program with 45 registers takes an encoded list of cells and returns a contiguous array of root pointers through halt. Each event gives the focus and two optional endpoints. A link or cut reports the root before the edit. For q events and s splices, the instruction bound is 22 + 17q + (800b² + 303b + 32)s. The [header loader](../Computation/Record/Header.lean) restores cell zero so that the path layout remains unchanged.
* [Network.path_program](../Algorithms/Graph/DynamicForest/PathQueries.lean) instantiates replay for the signed extraction trace. With N vertices plus edges and k = 1 + ⌊log₂ N⌋, at most 9N events and 9N(1+3k) splices give O(N k³) instructions at width 2k+14. The input includes the encoded event list. This accounts for the topology queries. The online extractor below chooses its own operations from the current balances and forest.
* [Machine.drainPath_spec](../Algorithms/Graph/DynamicForest/PathDrain.lean) updates an indexed weighted forest from a source pointer and budget. After exposure, the RAM reads the path length and excludes its final vertex. [Live.adjust_run](../Algorithms/Structures/Sequence/PathAdjust.lean) splits the path, subtracts the lesser of the budget and the cached prefix minimum, and rejoins the two pieces in at most 800b² + 275b + 52 instructions. An empty prefix accepts the full budget. [Machine.inspect_spec](../Algorithms/Graph/DynamicForest/PathInspect.lean) uses the same code with a zero budget on a nonnegative forest. It returns both endpoints of a zero edge or two null pointers. Rebalancing may change the stored tree. [The cleanup algorithm](../Algorithms/Graph/DynamicForest/Theory/Clean.lean) carries that tree into the next query.
* [Machine.bottleneck_program](../Algorithms/Graph/DynamicForest/PathBottleneck.lean) starts from a list encoding a rooted forest with positive edge weights, a source, and a budget. It returns the amount and all exhausted child addresses through halt. A [work stack](../Algorithms/Structures/Traversal/Stack.lean) drives the [cleanup loop](../Algorithms/Graph/DynamicForest/PathClear.lean) from the weights. With n vertices, d cuts and n < 2ᵇ, the program uses 45 registers, width 2b+16 and at most `cutCost b n d` instructions. The n term covers the initial preferred-path potential. [Machine.subtract_indexed](../Algorithms/Graph/DynamicForest/PathSubtract.lean) works with the persistent index in signed extraction and charges actual splices. [Machine.linkWeighted_spec](../Algorithms/Graph/DynamicForest/PathAssign.lean) installs a new weight and parent. The [three-vertex regression](../Tests/Graph/Forest.lean) sends one unit and reports both tied edges.
* [Extractor.extract_program](../Algorithms/Graph/Congestion/EngineCost.lean) runs signed matching extraction on the real RAM. With N vertices plus edges and k = 1 + ⌊log₂ N⌋ it uses 65 registers, width 2k+18 and at most 40 + 61620 N k³ instructions through halt. The [input](../Algorithms/Graph/Congestion/EngineImage.lean) includes singleton paths, balances, the stack of active sources and outgoing edges grouped by their signed tails. The sparse program below builds these lists itself. The program follows the current roots, cancels cycles and sends flow until the stack empties. The [result](../Algorithms/Graph/Congestion/EngineFinish.lean) is a count followed by triples of source address, destination address and amount. Their sums give the matching used by the controller. The [regression](../Tests/Graph/Forest.lean) checks that the output sends one unit across a two-edge path with one reversed edge.
* [Extractor.sparse_program](../Algorithms/Graph/Congestion/EngineRaw.lean) is the version used in [MatchingRun](../Algorithms/Graph/Congestion/MatchingRun.lean). The [input](../Algorithms/Graph/Congestion/EngineSparse.lean) starts with a fixed workspace for the numbered graph at zero flow. The [complete input](../Algorithms/Graph/Congestion/EngineExtent.lean) occupies at most 208(N+1)k cells including the workspace. It includes three sparse vectors in reverse processing order. The [input scans](../Algorithms/Graph/Congestion/Theory/SupportOrder.lean) use the solver’s source order for edges and the original vertex order for balances. Omitting rows outside the region preserves both streams. The stack order can change which valid transfer is chosen first. An edge record contains the slot, both original endpoint addresses and the signed flow. Each sink or source record contains a vertex address and an amount. The [record loop](../Computation/Record/Fold.lean) reads each stream once. The sign selects the outgoing list, then [insertion](../Algorithms/Structures/Traversal/BucketInsert.lean) updates its head and writes the record. The two [column scans](../Algorithms/Structures/ColumnScatter.lean) reuse a stack, leaving the active sources on it. Including the scans, the bound is 54 + 61664 N k³ instructions. The [tests](../Tests/Graph/Forest.lean) check the reversed edge and the zero count when all three streams are empty.
* [Weighted paths](../Algorithms/Graph/DynamicForest/Theory/Edges.lean) store the magnitude of each outgoing tree edge at its child. Splitting off the root excludes its placeholder from the minimum and subtraction. [Forest.indexed_peel](../Algorithms/Graph/Congestion/Theory/IndexedPeel.lean) proves equality with the signed reference query for the bottleneck and every residual magnitude. To [remove exhausted edges](../Algorithms/Graph/DynamicForest/Theory/Clean.lean), cut at a zero winner and check both fragments again. Starting from one path with c exhausted edges takes exactly 1+2c minimum queries and c cuts. The [signed path regression](../Tests/Graph/Forest.lean) checks c = 2 with a reversed edge. [Indexed.subtract](../Algorithms/Graph/Congestion/Theory/Subtract.lean) bounds splices plus the change in potential by (2+3c)(1+3b) and establishes the new index invariant for the surviving signed flow. [Weighted linking](../Algorithms/Graph/DynamicForest/Theory/Assign.lean) installs the new outgoing weight before changing the parent pointer.
* [Schedule](../Algorithms/Graph/Congestion/Theory/Schedule.lean) bounds the number of vertex and incident-edge records across **every** tape by b·72b·(n+2m). Write T = 6144b(3b+c). F bounds the fair solver price per augmented record. H prices local preparation and representation per record per round. The extraction program costs at most R = 54 + 61664 b³ instructions per local record. The [budget](../Algorithms/Graph/Congestion/Theory/Meter.lean) multiplies the record bound by (T+1)(F(b+7)+H+R+34(b+7)) + 93T². For the computed solver F is polynomial in b. Near-linear work in the graph size still requires polylogarithmic b and H.
* [Pricing](../Algorithms/Graph/Congestion/Theory/Pricing.lean) sums the client fees for the actual calls, with no game fee after a stop. [VisitRun and TrialRun](../Algorithms/Graph/Congestion/Charges.lean) pair those fees with the observed splits, forest charges, projection calls and pruning passes. The reusable [SC.Charged](../Foundations/Probability/Trajectory.lean) relation composes the costs along a tape. [Input.metered](../Algorithms/Graph/Congestion/Construction.lean) checks the resulting bill on the same event as the all-demand guarantee. `Priced` bounds a client-supplied fee schedule on equipped calls. The client must justify that the fees cover its implementation. The compiled approximator has its own instruction bound independent of this interface.
* [Input.nearly_linear](../Algorithms/Graph/Congestion/Work.lean) specializes the construction to a fee of at most C(bXY)ᵖ per augmented record, for integral upper bounds X on quality and Y on inverse accuracy. Take H ≤ Dbᑫ. With probability at least 1 − 2⁻ᵇ the all-demand bound and a charged execution hold together, with cost at most 2⁵⁶(C·2^(168p) + D + 1) b^(max(17p,q,1)+6) (n+2m). For m ≤ n² and capacities in [1,W], b is logarithmic in nW. The n term accounts for isolated vertices.
* In §6, [Residual.finish](../Algorithms/Graph/Congestion/Theory/Maximum.lean) corrects a feasible flow with a small divergence error and rescales it. A separating cut certifies its approximation relative to every feasible flow. [Input.maximum_flow](../Algorithms/Graph/Congestion/Theory/Reduction.lean) composes the sampled family with the external solver contract used by the paper. [Input.metered_flow](../Algorithms/Graph/Congestion/Work.lean) charges the actual hierarchy trace and the solver together. The time and output guarantees depend on the solver contract. The unconditional [finish_flow](../Algorithms/Graph/Congestion/Theory/Reduction.lean) is an existence theorem.

## Approximate maximum flow

[Accelerated.near_linear](../Algorithms/Graph/MaxFlow/Accelerated/Complexity.lean)
proves a **single online real-RAM program** for approximate maximum flow.
It reads the original edge arrays, two distinct terminal indices and a real
tolerance 0 < ε ≤ 1. A successful run returns a separating cut S and a
flow f on every original edge, in input order and original capacity units.
The [certificate](../Algorithms/Graph/MaxFlow/Accelerated/Solver.lean)
includes capacity feasibility and exact flow conservation. If q is the
flow value, every feasible value is at most (1+ε)q and the cut capacity
is at most (1+ε)q. This includes the case of optimum zero.

Write n and m for the numbers of vertices and edges, and k for the number
of positive-capacity edges. The input scan normalizes by the smallest
positive capacity, with unit scale when all capacities vanish. The [scale
parameter b](../Algorithms/Graph/FairFlow/Theory/Normalize.lean) is the bit
length of 4n³ + ⌈2C⌉, where C is the total normalized capacity.
Let W be the maximum normalized capacity rounded up, or zero when k = 0.
Set L = 3(⌊log₂(n+m+W+2)⌋+1)+6. The program computes a power of two
1/ε ≤ Y < 2/ε and uses field registers for accuracy-dependent counters.
Write H = L + ⌊log₂ Y⌋ + 4.

The instruction deadline T through halt and peak changed cells including
sampler scratch satisfy T+9 ≤ setup + solve, with setup bounded by
Lⁱ + 2⁵⁶²(n+m+1)L⁵¹ for a program-specific constant i. This common
accuracy-independent term includes the final repair. The [original
solver](../Algorithms/Graph/MaxFlow/Fixed/Complexity.lean) uses fair flow.
The accelerated solver uses a box-simplex game. The formal comparison
concerns the two upper bounds after setup.

| Program | Solve bound |
|---|---|
| Fair flow | 2¹⁴⁷(n+k)L¹⁷ H³ Y² |
| Accelerated | 2⁹²(n+k)L⁹ H² Y |

For each program the word width is at most D L for a fixed D, independently
of accuracy. [Both](../Algorithms/Graph/MaxFlow/Fixed/Verified.lean)
[programs](../Algorithms/Graph/MaxFlow/Accelerated/Verified.lean) use at
most 6193152 b⁴ n one-bit queries on every execution up to the deadline.
Fault, timeout and incorrect output together have probability at most 2⁻ᵇ.
One sampled hierarchy supports every adaptive query. The accelerated
certificate concerns the aggregate cut gap. It makes no per-edge fairness
claim.

[Accelerated.peak_bound](../Algorithms/Graph/MaxFlow/Accelerated/Space.lean)
also bounds changed cells by min(T, (512(n+m+W+2)³)ᴰ) + 1. The term
independent of ε is polynomial in graph size and spread. At width w,
`Correct.live_cells` counts the 3m+7 input cells as well, giving at
most min(3m+7+j, 2ʷ) main-memory cells after j steps through the deadline.
The random source uses at most one additional word.

### Cost before fixed-program compilation

[MaxFlow.verified](../Algorithms/Graph/MaxFlow/Run.lean) assembles the
hierarchy and solves for distinct terminals with 0 < ε ≤ 1. The
[setup](../Algorithms/Graph/MaxFlow/Request.lean) computes the dyadic
integer 1/ε ≤ Y < 2/ε and fills the 67 internal settings cells. A successful run returns a validation bit, a separating cut and
a feasible flow on every original edge. The cut capacity is at most
(1+ε) times the flow value, including when the optimum is zero.
There is no external solver premise. Timeout, machine fault and incorrect
output together have probability at most 2⁻ᵇ.

For a positive-edge count a, [MaxFlow.bounded](../Algorithms/Graph/MaxFlow/QueryBound.lean)
bounds the expected number of one-bit queries by 6193152 b⁴ n. The
instruction deadline plus nine, also a conservative workspace bound, is
at most

    2^560 b^51 (n+2m+1) + 2^147 b^16 (b+⌊log₂ Y⌋+4)^3 Y² ((b+1)n+a) + 4m.

This splits the cost of building the hierarchy from the ε-dependent solve.
The [word width](../Algorithms/Graph/MaxFlow/Width.lean) is O(log(n+m+2ᵇ)).
The 88-register program in this statement specializes to n,m,a,b.
It reads the raw graph arrays, the two terminal indices and ε.
The deadline includes setup and restoration of the original edge order.

The [box-simplex reduction](../Algorithms/Graph/MaxFlow/Theory/Bisection.lean)
uses bisection. The [accelerated arithmetic solver](../Algorithms/Graph/MaxFlow/Theory/Accelerated.lean)
discharges the saddle-point oracle with 1024 T Y (⌊log₂ d⌋+1) iterations
per threshold, where d is the number of signed tests and T bounds four
times the distortion. [One hierarchy](../Algorithms/Graph/MaxFlow/Theory/Simultaneous.lean)
works for all pairs and tolerances with failure probability at most 2⁻ᵇ.
The [sparse representation](../Algorithms/Graph/MaxFlow/Theory/SparseGame.lean)
uses four records per edge and hierarchy level. The [resident
search](../Algorithms/Graph/MaxFlow/Search.lean) reuses this representation
and repairs the last feasible endpoint once. [Regression tests](../Tests/Graph/MaxFlow.lean)
exercise both program contracts.

## Independent reference construction

[Optimize](../Algorithms/Graph/Congestion/Theory/Optimize.lean) gives a second way to produce the step hypotheses. Choose b positive with four times total capacity below 2ᵇ. For each candidate partition Q following P, use the sum of the two boundary degree functions as vertex weights. Minimize twice b times Q's total boundary degree plus the sum over its parts of a [dyadic penalty](../Algorithms/Graph/Congestion/Theory/Potential.lean) on their weights. The penalty adds the excess above each power of two from 1 through 2ᵇ⁻¹.

[Splitting every part along a cut](../Algorithms/Graph/Congestion/Theory/Split.lean) gives simultaneous mixing with α = 12b. Extracting an arbitrary set as a new part gives transfer with β = 3. Comparison with these candidates suffices because each [change in boundary degree](../Algorithms/Graph/Congestion/Theory/Change.lean) can be charged to the cut. For capacities at least one this yields b+1 levels and quality 576 b (b+1)².

[Work.hierarchy](../Applications/Cut/Uniform/Reference/Theory/BottomUp.lean) chooses b = 12 times the bit length of the vertex count after clipping and rounding. [Partitions](../Applications/Cut/Uniform/Routing/Theory/Partitions.lean) omits empty and full parts, enumerates the other owners and proves the list-based routing contract. [Work.bottomUp](../Applications/Cut/Uniform/Reference/Theory/BottomUp.lean) invokes the existing fast controller. The round and probability conclusions require only the original graph hypotheses. The work estimate has separate setup and solve premises. Finite minimization may inspect exponentially many candidates.

## Why the trimming call changes

[Appendix B, Claim B.1](https://arxiv.org/pdf/2407.04976v3#page=44) invokes the capacity condition of Theorem 5.10. Its displayed inequality omits the source term and uses εγ in the cut term. The required condition includes both source and sink and uses γ. Lean proves the [displayed inequality](../Algorithms/Graph/Congestion/Theory/AppendixB.lean) for every input satisfying the boundary-flow hypothesis and nonnegative parameters. The [fails_compatibility regression](../Tests/Graph/Trimming.lean) uses a path with capacities 4 and 1 and a second partition grouping the endpoints of the heavy edge. Take A to be the whole graph and R the leaf of the heavy edge. The hierarchy has mixing and transfer factors one. The initial source alone contributes four to the two-vertex part whose boundary capacity is one. With φ = 1/100, ε = 1/4 and κ = 1, the proposed multiplier is one. The regression proves that the displayed inequality holds for every part while the required hypothesis fails.

[Claim B.2](https://arxiv.org/pdf/2407.04976v3#page=45) has a separate problem. The [fails_delivery regression](../Tests/Graph/Trimming.lean) gives a compatible call whose result violates the delivery bound. Take the four-vertex path 0–1–2–3 of capacities 1, 2 and 16, with the singleton partition, A the full graph, R = {1}, φ = 1/32, ε = 1/4 and κ = 4. The cut consisting of just the source has a feasible flow saturating every outgoing edge, so it is fair even at factor one. It returns B empty. One unit of flow travels from 0 through 1. Deleting 1 isolates 0, whose boundary supply is one and whose permitted absorption is at most 24φ = 3/4. This violates the claimed delivery property.

The stronger [no_fair_answer](../Tests/Graph/Trimming.lean) rules out every 5/4-fair answer on the positive-capacity graph. The fair cut costs at most 2110/512. Vertex 2 must lie on the sink side since its sink edge alone costs 27/4. Putting vertex 1 on the source side would now cost at least 2 + 274/128, also too much. If vertex 0 were on the source side, fairness would force at least 4/5 + 3/10 units to leave it, while its source and root edges can deliver at most 129/128 + 1/256. Vertex 0 therefore survives for every answer and loses its only neighbor. The examples check integral input capacities and existence of corrected trimming answers.

The original call still gives the [cut and volume bounds](../Algorithms/Graph/Congestion/Theory/AppendixB.lean). Its [transit guarantee](../Algorithms/Graph/Congestion/Theory/AppendixB.lean) routes the required supply inside A ∖ B with zero supply and absorption at vertices in R. This suffices for Claim B.3 since mixing takes place in G[A]. The [shared delivery lemma](../Algorithms/Graph/Congestion/Theory/Trimming.lean) separates the set of vertices allowed for transit from the endpoints of the flow. The corrected proof restricts transit to A ∖ (R ∪ B).

The correction visits the [laminar family](../Algorithms/Graph/Congestion/Theory/Laminar.lean) from coarse to fine. When a test has excessive outstanding supply, move it to the source side and retain the supply created on its boundary. The [decrease](../Algorithms/Graph/Congestion/Theory/Supply.lean) pays for the removed volume and cut. The new call excludes this enlarged source region. This ensures that the remaining flow uses edges of the surviving induced graph. Its three stars obey a [combined capacity bound](../Algorithms/Graph/Congestion/Theory/TrimCall.lean). The cut and volume estimates [lift](../Algorithms/Graph/Congestion/Theory/Repair.lean) to the original R. These are changes to the paper's proof and subroutine.

## Verification status

The mathematical procedures use classical choice for the fallback fair answers and finite indexings. The weighted split uses the measured quantile algorithm. The strategy is fixed before sampling. The sign moments and uniform averages shared with nonuniform cut now live in [Foundations](../Foundations/Probability/). Their correctness and the probability bounds do not require an efficiency assumption. [RAM.online](../Applications/Cut/Uniform/Reference/Online.lean) uses the actual hierarchy at the program exit and charges its deadline and owner packing to the uniform-cut game. [RAM.priced](../Applications/Cut/Uniform/Reference/Deadline.lean) fixes the per-solve price at the checked deadline. [RAM.numerical](../Applications/Cut/Uniform/Reference/Numerical.lean) runs the adaptive numerical game with that deadline. Its failure bound of n⁻³ includes the online hierarchy. [RAM.Family.correct](../Applications/Cut/Uniform/Family/Run.lean) verifies the online machine through its final halt, including the [adaptive loop and mask comparison](../Applications/Cut/Uniform/README.md#from-the-first-turn-to-the-returned-mask). [RAM.Fixed.verified_simple](../Applications/Cut/Uniform/Fixed/Verified.lean) uses one [hierarchy builder](../Algorithms/Graph/FairFlow/Parameters/Builder.lean) for all scales and one complete program for all dimensions. The [regression clients](../Tests/Cut/Uniform/Congestion.lean) check parallel edges, a loop, an isolated vertex and an omitted full part.
