import Algorithms.Graph.FairFlow.ApproximatorCost
import Algorithms.Graph.FairFlow.ApproximatorShape
import Algorithms.Graph.FairFlow.EmitOrdinary
import Algorithms.Graph.FairFlow.RegionalPayload
import Algorithms.Graph.FairFlow.Theory.EdgeOrder
import Algorithms.Graph.FairFlow.CompileCuts
import Algorithms.Graph.FairFlow.CompileTrim
import Algorithms.Matrix.Workspace.Sweep
import Algorithms.Graph.FairFlow.PartitionRun

/-! Regression clients of the scheduled solver. Two parallel edges
of capacities 1 and 2, one self-loop and an isolated vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.FairClient
open Network Finset

-- Even an empty region needs three hub keys and a singleton level.
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic in
example (G : Network (Fin 2) Bool) {s : Data real 11} (h : Regional.Start s 0 0 0 1) :
    ∃ t, ExecWithin (M := real) 11 (Regional.setup 1 (3/2)) s t 2215 ∧
      OutputsSlice t.mem 152 [.inl 1,.inl 2] ∧ t.regs 6 = .inl 28 := by
  let c : Option Bool → Fin 2 → ℝ := fun _ _ => 0
  have nn : ∀ i v, v ∈ (∅ : Finset (Fin 2)) → 0 ≤ c i v := by simp
  have arcs : Regional.arcCount G ∅ c nn = 0 := by
    rw [Regional.arcCount,card_eq_zero]
    ext i
    cases i <;> simp [Network.attach,induced]
  obtain ⟨t,go,_,pair,_,stride,_⟩ := Regional.setup_spec (G := G) (ps := [])
    (nn := nn) (b := 1) (p := 0) (w := 11) (s := s) (3/2)
    (by rw [arcs]; exact h) (by rw [arcs,card_empty]; decide)
  rw [arcs,card_empty] at stride pair
  rw [card_empty] at go
  exact ⟨t,go,pair,stride⟩

-- A zero-capacity non-loop disappears during compaction. The loop
-- remains as two adjacency records but never triggers a regional game.
private def onlyLoop : Network (Fin 2) Bool where
  src _ := 0
  dst b := if b then 0 else 1
  cap b := if b then 3 else 0
  nonneg _ := by split <;> norm_num

-- In the regional solver the two incidences yield one live arc.
example :
    let o := Traversal.regionOrder (univ : Finset (Fin 2))
    let e := (Fintype.equivFin Bool).symm
    Regional.edges onlyLoop e o (fun _ _ => 0) (by simp) = [.inl true] := by
  intro o e
  have spec := Regional.edges_spec onlyLoop e o (fun _ _ => 0) (by simp)
  apply List.perm_singleton.mp
  · apply (List.perm_ext_iff_of_nodup spec.nodup (by simp)).mpr
    intro x
    rw [spec.mem]
    rcases x with (i|⟨i,v⟩)
    · cases i <;> simp [Network.attach,induced,onlyLoop]
    simp [Network.attach]

-- The directory starts at 5 and the six-word node pool at 7.
-- Even with an odd base the loop is emitted once and the zero edge is dropped.
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Network.Regional in
example {s : MatrixAlgorithms.D}
    (h : EdgeInput onlyLoop (Fintype.equivFin Bool).symm univ 5 19 s)
    (cur : s.regs 3 = .inl 21) (stop : s.regs 7 = .inl 23) (ptr : s.regs 4 = .inl 23)
    (data : OutputsSlice s.mem 21 (Network.vertices (Fintype.equivFin (Fin 2)) univ)) :
    ∃ t, ExecWithin (M := real) 5 emitOrdinary s t 134 ∧ t.regs 4 = .inl 26 ∧
      OutputsSlice t.mem 23 (recordCells univ (internal onlyLoop true)) := by
  have eq : ordinary onlyLoop univ = [internal onlyLoop true] := by
    unfold ordinary ordinaryKeys
    have kept : (outgoing onlyLoop (Fintype.equivFin Bool).symm (Traversal.regionOrder univ)).filter
        (fun i => decide (onlyLoop.dst i ∈ (univ : Finset (Fin 2)) ∧ onlyLoop.cap i ≠ 0)) = [true] := by
      apply List.perm_singleton.mp
      apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (outgoing_unique ..)) (by simp)).mpr
      intro i
      cases i <;> simp [mem_outgoing,onlyLoop]
    rw [kept]
    rfl
  have size : onlyLoop.regionSize univ = 6 := by rw [regionSize,records_total]; decide
  obtain ⟨t,go,_,endAt,out,_⟩ := h.ordinary (w := 5) cur (by simpa using stop) ptr
    (by decide) (by decide) (by decide) (by decide) (by rw [eq]; decide) data
  rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at out endAt
  rw [size] at go
  exact ⟨t,go,endAt,out⟩

example : onlyLoop.Compiled .skip 0 0 := by
  apply loops_approximator
  intro e
  cases e <;> simp [onlyLoop]

-- Zero vertices also means zero sampled words, so the draw stride is zero.
example (G : Network (Fin 0) (Fin 0)) : G.Compiled .skip 0 0 :=
  G.loops_approximator (fun i => Fin.elim0 i)

-- Even the version with per-level tables skips all games and all
-- table divisions on the empty graph.
example (G : Network (Fin 0) (Fin 0)) :
    G.CompiledUsing (G.pruneCode .skip .skip 0) (pruneRate G.autoBits 0 0) (G.pruneLimit 0) := by
  apply compile_prune
  · intro ps l x xs ys r y j ε d fr
    simpa using fr.toCall.vertices.2
  intro ps l x xs ys y d rounds fr
  simpa using fr.toCall.vertices.2

-- The star has total mass 12. Removing the unit leaf leaves exactly
-- 11, so equality takes the stopped branch of the game.
private def star : Network (Fin 3) Bool where
  src _ := 0
  dst i := if i then 2 else 1
  cap i := if i then 5 else 1
  nonneg _ := by split <;> norm_num

example : ¬star.stopped id univ univ ∧ star.stopped id univ {0,2} := by
  rw [Traversal.stopped_iff,Traversal.stopped_iff]
  norm_num [weight,rootWeight,degree,Network.column,star,Fintype.sum_bool,Fin.sum_univ_succ]

-- With one global block the center has zero original boundary weight.
-- Removing leaf 1 gives it unit supply and unit surviving root weight.
example : let c := Traversal.trimCaps star (fun _ => 0) univ {1} 2
    c none 0 = conductance 2/16 ∧ c (some true) 0 = 1 ∧ c (some false) 0 = 0 := by
  norm_num [Traversal.trimCaps,trimSpokes,spokes,trimSource,trimSink,trimSupply,
    incident,rootWeight,degree,induced,Network.column,refine_eq,label_eq,star,Fintype.sum_bool]

-- The inactive row has the smallest projection and a large original
-- weight. The active moments tie, so the lower strict side wins.
example : Traversal.gameSide ({0,1,2} : Finset (Fin 4)) ![1,1,1,100] ![-1,0,1,-50] = {0} := by
  let W : Finset (Fin 4) := {0,1,2}
  let d := masked W ![1,1,1,100]
  let p : Fin 4 → ℝ := ![-1,0,1,-50]
  have sub : W ⊆ univ := subset_univ _
  have pad := splitMeter_padding (p := p) (q := masked W p) (d := d) sub
    (fun v _ h => by simp [d,masked,h]) (fun v h => by simp [masked,h])
    (by intro v _; fin_cases v <;> norm_num [d,W,masked]) (by norm_num [d,W,masked])
  change (splitMeter W d (masked W p)).1.2 = {0}
  have total : ∑ i, d i = 3 := by norm_num [d,W,masked,Fin.sum_univ_succ]
  have center : (MatrixAlgorithms.Order.quantile p d univ ((∑ i, d i)/2)).1 = 0 := by
    rw [total]
    symm
    apply MatrixAlgorithms.Order.quantile_of_crossing p d _
      (by norm_num) (by rw [total]; norm_num)
    · norm_num [sum_filter,Fin.sum_univ_succ,p,d,W,masked]
    · norm_num [sum_filter,Fin.sum_univ_succ,p,d,W,masked]
    intro v _
    fin_cases v <;> norm_num [d,W,masked]
  rw [← pad]
  simp only [splitMeter,Prod.fst_sum,Prod.snd_sum,center]
  ext i
  fin_cases i <;> norm_num [sum_filter,Fin.sum_univ_succ,p,d,W,masked]

-- At tolerance 1/4 and conductance 1/16 the inactive vertex
-- still receives the source buffer, but contributes no sink capacity.
open Traversal in
example :
    let fs := spokeForms (1/4) (1/16)
    let value (i : Option Bool) (v : Fin 3) :=
      (fs.get (spokeIndex i)).eval (if v ∈ ({0,1} : Finset (Fin 3)) then 1 else 0)
        (if v = 0 then 1 else 0) (star.rootWeight id univ v)
    value none 0 = 3/64 ∧ value (some true) 0 = 15/32 ∧ value (some false) 1 = 3/4 ∧
      value (some true) 2 = 5/64 ∧ value (some false) 2 = 0 := by
  norm_num [spokeForms,spokeIndex,Regional.hubIndex,MatrixAlgorithms.Kernel.WeightedAffine.Form.eval,
    rootWeight,degree,Network.column,star,Fintype.sum_bool,Fin.sum_univ_succ]

-- The edge of weight five leaves the region. Only the internal
-- edge of weight one creates supply, and only at the surviving center.
private theorem star_supply :
    let A : Finset (Fin 3) := {0,1}
    let W : Finset (Fin 3) := {0}
    star.trimSupply A (A \ W) = ![1,0,0] := by
  dsimp only
  rw [star.supply_eq (by decide)]
  funext i
  fin_cases i <;> norm_num [incident,degree,Network.column,star,label_eq,Fintype.sum_bool]

-- The last partition has a single block with no outgoing edge. Its
-- positive regional supply marks the center and keeps the removed leaf.
example :
    let A : Finset (Fin 3) := {0,1}
    let P : Fin 3 → Fin 3 := fun _ => 0
    star.pruned [P] 1 A (A \ {0}) = A := by
  classical
  dsimp only
  rw [pruned_eq,removed_local]
  apply Subset.antisymm (union_subset sdiff_subset (filter_subset _ _))
  intro v hv
  refine mem_union_right _ (mem_filter.mpr ⟨hv,fun _ => 0,by simp [levels],?_⟩)
  unfold overfull
  rw [star_supply]
  norm_num [block,cut,cross]

private def net : Network (Fin 3) (Fin 3) where
  src _ := 0
  dst i := if i = 2 then 0 else 1
  cap i := if i = 1 then 2 else 1
  nonneg _ := by split <;> norm_num

example : LevelOrder.Run (id : Fin 0 → Fin 0) [] 8 :=
  LevelOrder.run _ _ (by decide) (by decide)

example {H : ℕ} {t : net.Sample} (h : net.Certificate H t) :
    net.RestoredAnswerFor (LevelOrder.tests (net.refined t)) (LevelOrder.layers (net.refined t))
      0 1 2 (1/2) :=
  (h.owner_answer (u := 0) (v := 1) (Y := 2) (ε := 1/2)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)).2

example {H : ℕ} {t : net.Sample} (h : net.Certificate H t) :
    net.PartitionRun t 0 2 1 1 ∧
      net.ValidatedAnswer (LevelOrder.tests (net.refined t)) 0 2 1 1 :=
  h.partition_answer (by decide) (by decide) (by norm_num) le_rfl (by norm_num)

private theorem input : net.Input 8 := by
  constructor
  · decide
  · intro i; simp [net]; split <;> norm_num
  · norm_num
  norm_num [net,Fin.sum_univ_succ]

example : net.accepts 0 1 (3/2) {0} (fun _ => 0) = false := by
  rw [Bool.eq_false_iff,ne_eq,accepts_iff]
  intro h
  have := h.across 0
  norm_num [net,cross] at this

example : net.accepts 0 1 1 {0} (fun i => if i = 2 then 0 else net.cap i) = true := by
  rw [accepts_iff]
  constructor
  · simp [Separates]
  · intro i; fin_cases i <;> norm_num [net]
  · refine ⟨3,?_⟩
    funext v
    fin_cases v <;> norm_num [Network.net,net,column,pair,Fin.sum_univ_succ]
  intro i
  fin_cases i <;> norm_num [net,cross]

example (H : ℕ) :
    SC.risk (fun t : Tape (Fin 3) 8 (confidence 8 8) =>
      net.measuredCalls 8 t ∧ net.Approximates (net.partitions 8 t)
        (qualityBound 8 (confidence 8 8))) ≤ 1/2^8 :=
  (SC.risk_mono (fun _ h => ⟨h.2.2.1,h.1⟩)).trans (input.scheduled H)

private theorem isolated {ε q : ℝ} {f : Fin 3 → ℝ}
    (h : net.ApproxMax 0 2 ε q f) : q = 0 := by
  obtain ⟨pos,bd,eq,_⟩ := h
  have z : net.cut {0,1} = 0 := by norm_num [cut,cross,net,Fin.sum_univ_succ]
  have sep : Separates (0 : Fin 3) 2 {0,1} := by simp [Separates]
  exact le_antisymm ((value_le_cut sep ⟨_,eq,bd⟩).trans_eq z) pos

example :
    SC.risk (fun u : Tape (Fin 3) 8 (confidence 8 8) =>
      let z := net.solveWith (net.partitions 8 u) 0 2 8 (2^56*8^7) 2
      net.computedCalls 8 u ∧ z.2.1 = 0) ≤ 1/2^8 := by
  apply le_trans _ (input.computed_flow (s := 0) (t := 2) (by decide)
    (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num))
  apply SC.risk_mono
  intro u ok
  obtain ⟨calls,_,_,ans,_⟩ := ok
  exact ⟨calls,isolated ans⟩


private def fractional (a : ℝ) (ha : 0 ≤ a) : Network (Fin 2) Bool where
  src _ := 0
  dst _ := 1
  cap i := if i then a else 0
  nonneg _ := by split; exact ha; exact le_rfl

-- Empty arrays and nonempty arrays of zeros both use the default unit.
private def empty : Network (Fin 3) (Fin 0) where
  src := Fin.elim0
  dst := Fin.elim0
  cap := Fin.elim0
  nonneg i := i.elim0

private def nullGraph : Network (Fin 0) (Fin 0) where
  src := Fin.elim0
  dst := Fin.elim0
  cap := Fin.elim0
  nonneg i := i.elim0

-- The complete compiler covers parallel edges, a loop and an isolated vertex.
example :
    net.RunUsing net.approximatorCode (approximatorRate net.autoBits)
      (net.widthUsing net.approximatorCode net.approximatorLimit) (le_max_left ..) :=
  net.verified_approximator.1

-- Move the positive capacity from a loop to a non-loop. The input
-- changes but the same compiled instructions run in both cases.
example : programUsing onlyLoop.approximatorCode =
    programUsing (fractional 3 (by norm_num)).approximatorCode :=
  (same_approximator (G := onlyLoop) (H := fractional 3 (by norm_num)) rfl rfl rfl rfl).1

example (a : ℝ) (ha : 0 ≤ a) :
    let G := fractional a ha
    G.approxTime (approximatorRate G.autoBits) ≤ 2^560*G.autoBits^51*7 := by
  have size : Fintype.card (Fin 2)+2*Fintype.card Bool+1 = 7 := by decide
  exact size ▸ (fractional a ha).approximator_time

example : nullGraph.CompiledUsing nullGraph.approximatorCode
    (approximatorRate nullGraph.autoBits) nullGraph.approximatorLimit :=
  nullGraph.verified_approximator

example : nullGraph.SetupRun ∧ nullGraph.autoBits = 1 := by
  refine ⟨nullGraph.setup_run,?_⟩
  simp [autoBits,normalized,live]

example : empty.SetupRun ∧ empty.autoBits = 7 := by
  refine ⟨empty.setup_run,?_⟩
  norm_num [autoBits,normalized,live]

example : empty.UnitRun ∧ empty.indexed.unitWeight = 1 := by
  refine ⟨empty.unit_run, ?_⟩
  rw [indexed_unit]
  simp [unitCap,live]

example : (fractional 0 le_rfl).UnitRun ∧ (fractional 0 le_rfl).indexed.unitWeight = 1 := by
  refine ⟨unit_run _, ?_⟩
  rw [indexed_unit]
  simp [unitCap,live,fractional]

example : empty.CompactRun ∧ MatrixAlgorithms.indices empty.liveIndex = [] := by
  refine ⟨empty.compact_run, List.eq_nil_of_length_eq_zero ?_⟩
  simp [MatrixAlgorithms.indices,live]

example : (fractional 0 le_rfl).CompactRun ∧ MatrixAlgorithms.indices (fractional 0 le_rfl).liveIndex = [] := by
  refine ⟨compact_run _, List.eq_nil_of_length_eq_zero ?_⟩
  simp [MatrixAlgorithms.indices,live,fractional]

example : (fractional (1/3) (by norm_num)).CompactRun ∧
    MatrixAlgorithms.indices (fractional (1/3) (by norm_num)).liveIndex = [(Fintype.equivFin Bool true).val] := by
  let G := fractional (1/3) (by norm_num)
  refine ⟨compact_run _, ?_⟩
  have eq : live G.cap = {true} := by ext i; cases i <;> norm_num [G,fractional]
  have same (i) : G.liveIndex i = Fintype.equivFin Bool true := by
    have sub : live G.cap ⊆ {true} := eq.le
    exact congrArg (Fintype.equivFin Bool) (mem_singleton.mp (sub (G.liveOrder i).property))
  change List.ofFn (fun i => (G.liveIndex i).val) = _
  simp [same,eq]

private theorem thirdUnit : (fractional (1/3) (by norm_num)).unitCap = 1/3 := by
  let G := fractional (1/3) (by norm_num)
  have eq : live G.cap = {true} := by ext i; cases i <;> norm_num [G,fractional]
  change G.unitCap = _
  simp [unitCap,eq]
  simp [G,fractional]

example : (fractional (1/3) (by norm_num)).indexed.unitWeight = 1/3 := by
  rw [indexed_unit,thirdUnit]

example : (fractional (1/3) (by norm_num)).normalized.cut {0} = 1 := by
  let G := fractional (1/3) (by norm_num)
  change G.normalized.cut {0} = _
  rw [normalized_cut,thirdUnit]
  norm_num [cut,cross,G,fractional]

example (a : ℝ) (ha : 0 ≤ a) :
    let G := fractional a ha
    let b := G.autoBits
    SC.risk (fun t : G.Sample =>
      G.Evaluates (G.sampled t) (qualityBound b (confidence b b)) (fairWidth b)) ≤ 1/2^b :=
  (SC.risk_mono (fun _ ok => ok.2.2.2.2)).trans (fractional a ha).sampled_evaluates

-- Refinement handles a header with no vertices and an empty suffix.
example : Refinement.Run (Equiv.refl (Fin 0)) id [] 8 :=
  Refinement.run _ _ _ le_rfl (by decide) (by decide)

-- The computed labels retain both the all-demand guarantee and later
-- certified flow answers, even when the sink is isolated.
example {H : ℕ} {t : net.Sample} (h : net.Certificate H t) :
    net.Approximates (net.refined t) (qualityBound net.autoBits (confidence net.autoBits net.autoBits)) ∧
    net.RestoredAnswer (net.refined t) 0 2 1 1 :=
  ⟨h.refined.2.2.1,h.refined_answer (by decide) (by decide) zero_lt_one le_rfl (by norm_num)⟩

-- The generator law on this graph includes the isolated vertex.
example :
    let b := net.autoBits
    let n := signCount b (Fintype.card (Fin 3))
    let e := Fintype.equivFin (Fin 3)
    (RAMLib.Words.run .word (signWidth b) 0 n 1).expectReal (fun cfg =>
      RAMLib.Words.miss (net.SampleOK (signLayout b e (RAMLib.Words.observe 0 n 1 cfg)))) ≤
        1/2^b :=
  (net.sampled_bits (Fintype.equivFin _)).2.2.2.2.2

-- One event includes the trace and every later flow request.
example (H : ℕ) : net.Generated (Fintype.equivFin _) (net.Certificate H) :=
  net.sampled_execution H _

-- In a later request, the solver can use the very order emitted by
-- compaction. The isolated sink admits only a zero flow value.
example (H : ℕ) (u : net.Sample) (h : net.Certificate H u) :
    let b := net.autoBits
    let z := net.solverGraph.fairAlgorithm (testsAt (net.sampled u)) 0 2 b (2^56*b^7) 1
    let f := z.2 ∘ (orderPerm net.liveOrder).symm
    net.RestoreRun net.liveOrder f ∧ net.sent z.1 (net.restore f) = 0 := by
  obtain ⟨_,_,restore,_,ans,_⟩ :=
    h.solve 0 2 (by decide) (Y := 1) (by decide) (ε := 1) zero_lt_one le_rfl (by norm_num)
  exact ⟨restore,isolated ans⟩

-- Restoring the empty active graph cannot create flow on either deleted edge.
private theorem restoreZero (f : ↥(live (fractional 0 le_rfl).cap) → ℝ) :
    (fractional 0 le_rfl).restore f = 0 := by
  funext i
  simp [restore,pad,live,fractional]

-- The full run returns a successful bit and both deleted edge slots.
example (H : ℕ) (t : (fractional 0 le_rfl).Sample)
    (h : (fractional 0 le_rfl).Certificate H t) :
    let G := fractional 0 le_rfl
    let b := G.autoBits
    let z := G.solverGraph.fairAlgorithm (testsAt (G.sampled t)) 0 1 b (2^56*b^7) 2
    G.RestoredFlowRun (G.sampled t) 0 1 2 (1/2) ∧
    (Balance.restoredResult G 0 1 (1+1/2) z).1 = 1 ∧
    (Balance.restoredResult G 0 1 (1+1/2) z).2.2 = [0,0] := by
  obtain ⟨run,eq,_⟩ := h.restored (u := 0) (v := 1) (by decide)
    (Y := 2) (by decide) (ε := 1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨run,congrArg Prod.fst eq,?_⟩
  rw [eq,restoreZero]
  simp [MatrixAlgorithms.COO.flatten,List.ofFn_succ]

-- The saved indices identify the flow slots even for an empty support.
example (f : ↥(live (fractional 0 le_rfl).cap) → ℝ) :
    let G := fractional 0 le_rfl
    G.RestoreRun G.liveOrder f ∧
      MatrixAlgorithms.Indexed.scaledResult (G.restoreInput G.liveOrder f, G.unitCap) =
        List.ofFn (0 : MatrixAlgorithms.Vec (Fintype.card Bool)) := by
  intro G
  refine ⟨G.restore_live f, ?_⟩
  rw [restore_result]
  apply congrArg List.ofFn
  funext i
  simp [MatrixAlgorithms.COO.flatten,restore,pad,G,live,fractional]

example (f : ↥(live net.cap) → ℝ) :
    (net.restoreInput net.liveOrder f).index = net.liveIndex ∧
      net.RestoreRun (Fintype.equivFin _).symm f :=
  ⟨rfl,net.restore_run _ _⟩

-- The online program preserves the caller's memory after the last bit.
example (H : ℕ) (mem : ℕ → ℕ ⊕ ℝ) :
    let b := net.autoBits
    let n := signCount b (Fintype.card (Fin 3))
    let e := Fintype.equivFin (Fin 3)
    (RAMLib.Online.run (RAMLib.Online.Flat.step (coinSource b) coinProgram)
      (15*n+3) (0,coinStart n mem)).expectReal
        (fun a => a.result.elim 1 (fun y => RAMLib.Random.miss (net.Installed e H mem y))) ≤
          1/2^b :=
  (net.sampled_online _ H mem).2.2.2

-- Empty input has deadline 124 and uses no fair queries in expectation.
example :
    let src := inputSource nullGraph.autoBits (Fintype.card (Fin 0)) (Fintype.card (Fin 0))
    let z := RAMLib.Online.run (RAMLib.Online.Flat.step src inputProgram)
      124 (0,MatrixAlgorithms.initial nullGraph.rawCells)
    (RAMLib.Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ 0 := by
  have h := (nullGraph.sampled_input (Fintype.equivFin _) 0).2.2.2.1
  have bits : nullGraph.autoBits = 1 := by simp [autoBits,normalized,live]
  simpa only [bits,Fintype.card_fin,inputTime,signCount,Nat.mul_zero,Nat.cast_zero] using h

-- The first of two parallel edges is deleted. The same output contains
-- the index of the retained edge and all of the certified signs.
example (a : ℝ) (ha : 0 < a) (H : ℕ) :
    let G := fractional a ha.le
    let e := Fintype.equivFin (Fin 2)
    let b := G.autoBits
    let src := inputSource b (Fintype.card (Fin 2)) (Fintype.card Bool)
    let z := RAMLib.Online.run (RAMLib.Online.Flat.step src inputProgram)
      (inputTime b 2 2) (0,MatrixAlgorithms.initial G.rawCells)
    z.expectReal (fun x => x.result.elim 1 (fun y => RAMLib.Random.miss (G.RawOutput e H y))) ≤
      1/2^b := by
  simpa only [Fintype.card_fin,Fintype.card_bool] using
    ((fractional a ha.le).sampled_input (Fintype.equivFin _) H).2.2.2.2

-- Two rows, three columns, with zero-based indexing.
example (x : RAMLib.Words.Buffer 6 1) :
    RAMLib.Words.Layout.rows 2 (RAMLib.Words.Layout.bits (Equiv.refl (Fin 3))) x 1 0 =
      finTwoEquiv (x 3) := rfl

-- One nonzero test row and one isolated vertex with zero boundary.
-- The same code runs even if the requested round count vanishes.
example (T : ℕ) (d : Fin 3 → ℝ) :
    Balance.Run net (fun i : Bool => if i then {0} else {2}) 3 14 T d := by
  apply Balance.pass_program (w := 8) _ le_rfl (by decide)
  constructor <;> norm_num [testEntries,Fintype.sum_bool]

-- Parallel edges and a disconnected vertex. The empty correction schedule
-- goes straight to the reverse traversal.
example (T L : ℕ) (κ : ℝ) (d : Fin 3 → ℝ) :
    Balance.RepairRun net (fun i : Bool => if i then {0} else {2}) 3 14 T L κ d := by
  apply Balance.repair_program (w := 8) _ le_rfl (by decide)
  constructor <;> norm_num [testEntries,Fintype.sum_bool]

-- The full program also exports whether its answer satisfies the supplied
-- fairness threshold, for every refinement and correction schedule.
example (T L M : ℕ) (δ c : ℝ) (hd : 0 < δ) :
    Balance.FairRun net (fun i : Bool => if i then {0} else {2}) 3 8 T L M 0 1 δ c := by
  apply Balance.fair_program _ le_rfl (by decide) (by decide) hd
  constructor <;> norm_num [testEntries,Fintype.sum_bool]

-- The isolated row has cost zero. The machine gathers the cost and
-- divides both signed entries safely, even with no refinement steps.
private def rows : Bool → Finset (Fin 3) := fun i => if i then {0} else {2}

private def layout : MatrixAlgorithms.COO.Layered rows Bool :=
  MatrixAlgorithms.COO.Layered.ofDisjoint id (fun _ _ eq _ _ _ => eq)

-- Both orientations use the same seed cost even when a row has zero cost.
example (i : Bool) :
    let neg := signedOrder Bool (i,false)
    let pos := signedOrder Bool (i,true)
    pos.val = neg.val + 1 ∧
    Balance.seedIndex (I := Bool) neg = Balance.seedIndex (I := Bool) pos ∧
    (Balance.seedIndex (I := Bool) pos).val = neg.val / 2 + 1 := by
  simp [Balance.seedIndex,signedOrder_val,← testNumber_succ]

-- The extra singleton duplicates an existing set but has its own seed
-- row. It contributes no extra signed entry or denominator lookup.
example : (seedPositions layout 0).length = 3 ∧ (signedPositions layout 0).length = 4 ∧
    (Balance.costCells layout 0).length = 4 := by
  obtain ⟨_,seed⟩ := seedPositions_order layout 0
  obtain ⟨_,signed⟩ := signedPositions_order layout 0
  simp only [Balance.costCells,List.length_map,seed,signed,List.length_ofFn,seed_size,balance_size]
  norm_num [testEntries,rows,Fintype.sum_bool]

-- The same blank level supports both a new source and a new sink.
example (T L M : ℕ) (δ c : ℝ) :
    let f := Fintype.equivFin (Fin 3)
    let xs := Balance.restoredInput net rows layout 3 T L M 0 1 δ c
    (xs.set 64 (.inl (f 2).val)).set 65 (.inl (f 0).val) =
      Balance.restoredInput net rows layout 3 T L M 2 0 δ c :=
  Balance.retarget net layout 3 T L M 0 1 2 0 δ c

-- Only one copy of the three coordinate arrays is needed for both
-- incidence actions and the boundary scan.
example : net.indexed.cells.length = 12 := by
  rw [Graph.cells_length]
  decide

example : Balance.layoutData net rows layout 0 1 3 = [] ∧
    Balance.layoutData net rows layout 0 1 4 = [] ∧
    Balance.layoutData net rows layout 0 1 5 = [] ∧
    Balance.layoutData net rows layout 0 1 6 = [] ∧
    Balance.layoutData net rows layout 0 1 8 = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- The only input pages contain two terminals, the three levels
-- of owner labels and the three graph arrays.
example : (Balance.layoutData net rows layout 0 1 1).length = 12 := by
  change (Balance.ownerCells rows 0 layout).length = _
  rw [Balance.owner_length]
  decide

example : (Balance.layoutData net rows layout 0 1 0).length = 2 := by
  change (MatrixAlgorithms.Workspace.keys (Balance.terminals (0 : Fin 3) 1)).length = _
  rw [MatrixAlgorithms.Workspace.keys,List.length_ofFn]

example (T L M : ℕ) (δ c : ℝ) :
    (Balance.layoutInput net rows layout 3 T L M 0 1 δ c).length = 148 := by
  rw [Balance.layoutInput,MatrixAlgorithms.Workspace.length,Balance.stride]

example (T L M : ℕ) (δ c : ℝ) (hd : 0 < δ) :
    Balance.LayoutRun net rows layout 3 1 8 T L M 0 1 δ c := by
  apply Balance.layout_program _ le_rfl (by decide) _ (by decide) (by decide) hd
  · constructor <;> norm_num [testEntries,rows,Fintype.sum_bool]
  · rw [Balance.owner_length,Balance.stride]
    decide

example :
    MatrixAlgorithms.Indexed.Boundary.output net.endpoints
      (owners (costLayers rows 0 layout)) = net.seedCosts rows 0 :=
  net.boundaries _

-- A tied level is indivisible even when the first item alone has negative mass.
example : MatrixAlgorithms.Order.cutoff (fun i : ℕ => if i = 2 then 0 else 1)
    (fun i => if i = 0 then -1 else 1) [0,1,2] 0 0 = 0 := by
  norm_num [MatrixAlgorithms.Order.cutoff]

end GraphAlgorithms.Congestion.FairClient
