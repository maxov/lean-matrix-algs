import Algorithms.Graph.FairFlow.Raw

/-! The solver page and the restored flow use precisely the edge order
emitted by compaction. No edge sorting or lookup table is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Indexed Cslib.GenericRAM
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

def solverGraph := G.normalized.reindex (orderPerm G.liveOrder)

theorem solverGraph_indexed : G.solverGraph.indexed = G.normalized.indexedBy G.liveOrder :=
  G.normalized.indexed_reindex G.liveOrder

variable [DecidableEq V] {I J : Type} [Fintype I] [Fintype J]
    {C : I → Finset V} (o : COO.Layered C J) (s t : V)

omit [DecidableEq V] in
theorem preparedCells_page :
    G.preparedCells = .inl G.autoBits :: .inl (Fintype.card V) :: .inr G.unitCap ::
      (indexEnc.encode (indices G.liveIndex) ++ Balance.layoutData G.solverGraph C o s t 2) := by
  change G.preparedCells = _ :: _ :: _ :: (_ ++ G.solverGraph.indexed.cells)
  rw [solverGraph_indexed]
  rfl

theorem restoreCells_report (c : ℝ) (z : Finset V × (↥(live G.cap) → ℝ)) :
    scaledEnc.encode (G.restoreInput G.liveOrder (z.2 ∘ (orderPerm G.liveOrder).symm),G.unitCap) =
      (vectorEnc.encode (Balance.result G.solverGraph s t c z).2.2 ++
        (indexEnc.encode (indices G.liveIndex) ++ [.inl (Fintype.card E)])) ++ [.inr G.unitCap] := by
  change _ = (vectorEnc.encode (List.ofFn (COO.flatten z.2)) ++ _) ++ _
  rw [flatten_reindex G.liveOrder]
  rfl


variable {G} {e : V ≃ Fin (Fintype.card V)} {H : ℕ} {y : RAMLib.Online.Flat.Exit 24}

theorem RawOutput.compact (h : G.RawOutput e H y) :
    let p := COO.height (Fintype.card E)-1
    let k := Fintype.card ↥(live G.cap)
    y.2.mem p = .inl G.autoBits ∧ y.2.mem (p+1) = .inl (Fintype.card V) ∧
    y.2.mem (p+2) = .inr G.unitCap ∧
    OutputsSlice y.2.mem (p+3) (indexEnc.encode (indices G.liveIndex)) ∧
    OutputsSlice y.2.mem (p+3+(k+1)) (G.normalized.indexedBy G.liveOrder).cells := by
  have cells := h.2.1
  change OutputsSlice _ _ (.inl G.autoBits :: .inl (Fintype.card V) :: .inr G.unitCap ::
    (indexEnc.encode (indices G.liveIndex) ++ (G.normalized.indexedBy G.liveOrder).cells)) at cells
  rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at cells
  have split := MatrixAlgorithms.split (s := y.2) cells.2.2.2
  rw [index_length] at split
  exact ⟨cells.1,cells.2.1,cells.2.2.1,split⟩

theorem RawOutput.pages (h : G.RawOutput e H y) :
    let p := COO.height (Fintype.card E)-1+3
    let k := Fintype.card ↥(live G.cap)
    OutputsSlice y.2.mem p (indexEnc.encode (indices G.liveIndex)) ∧
    OutputsSlice y.2.mem (p+(k+1)) (Balance.layoutData G.solverGraph C o s t 2) := by
  obtain ⟨_,_,_,idx,edges⟩ := h.compact
  rw [← G.solverGraph_indexed] at edges
  exact ⟨idx,edges⟩

theorem Certificate.solve {tape : G.Sample} (h : G.Certificate H tape)
    (ne : s ≠ t) {Y : ℕ} (pos : 0 < Y) {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let ps := G.sampled tape
    let b := G.autoBits
    let z := G.solverGraph.fairAlgorithm (testsAt ps) s t b (2^56*b^7) Y
    let f := z.2 ∘ (orderPerm G.liveOrder).symm
    let q := G.sent z.1 (G.restore f)
    G.solverGraph.FlowRun ps b s t Y ε ∧
    G.solverGraph.accepts s t (1+ε) z.1 z.2 = true ∧
    G.RestoreRun G.liveOrder f ∧ G.Fair s t (1+ε) z.1 (G.restore f) ∧
    G.ApproxMax s t ε q (G.restore f) ∧ G.cut z.1 ≤ (1+ε)*q := by
  obtain ⟨run,ok,answer⟩ := h.compacted s t ne Y pos ε he hi inv
  exact ⟨run,ok,h.unscale _ _,answer⟩

end GraphAlgorithms.Congestion.Network
