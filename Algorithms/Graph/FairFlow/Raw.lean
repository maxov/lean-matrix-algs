import Algorithms.Graph.FairFlow.Online
import Algorithms.Graph.FairFlow.SignCount

/-! One online RAM program starts with the original graph arrays.
The normalized graph, retained indices and sign table coexist on exit. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Cslib RAMLib RAMLib.Online RAMLib.Online.Flat

def inputWidth (b n m : ℕ) := max (signWidth b) (WordRAM.logWidth 8 (n+m+b)) + 1

def inputSource (b n m : ℕ) : Online.Source :=
  ⟨.word,inputWidth b n m,1,(sign_wide b).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold inputWidth; omega))⟩

def inputProgram := (Buffer.after prepareSigns signSlots).program (signSlots 0)

def inputTime (b n m : ℕ) := 71*m+4*b+117+(15*signCount b n+3)

theorem input_space {b n m k : ℕ} (hk : k ≤ m) (fit : signCount b n < 2^signWidth b) :
    let w := inputWidth b n m
    n < 2^w ∧ b+1 < 2^w ∧ signFactor < 2^w ∧
    signBase m k + signCount b n < 2^w ∧ (Buffer.after prepareSigns signSlots).size < 2^w := by
  let a := max (signWidth b) (WordRAM.logWidth 8 (n+m+b))
  have room := (space_of_width (show WordRAM.logWidth 8 (n+m+b) ≤ a from le_max_right ..)).2
  have small := fit.trans_le (Nat.pow_le_pow_right (by decide) (show signWidth b ≤ a from le_max_left ..))
  have wide : 2^23 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by unfold a signWidth; omega)
  have factor : signFactor < 2^23 := by decide
  have code : (Buffer.after prepareSigns signSlots).size < 2^23 := by decide
  unfold a at room small wide
  dsimp only [inputWidth]
  rw [pow_succ]
  unfold signBase COO.width COO.height COO.weights COO.columns
  omega

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E)

def rawCells := Edges.graphEnc.encode ⟨_,_,G.indexed⟩

omit [DecidableEq E] in
theorem rawCells_length : G.rawCells.length = COO.width (Fintype.card E) := by
  change (G.indexed.cells ++ [Sum.inl (β := ℝ) (Fintype.card V)]).length = _
  rw [List.length_append,Graph.cells,COO.triples_length]
  rfl

def preparedCells := Edges.preparedEnc.encode (G.autoBits,Fintype.card V,G.unitCap,
  indices G.liveIndex,(G.normalized.indexedBy G.liveOrder).coords.triples)

theorem preparedCells_eq :
    G.preparedCells = Edges.preparedEnc.encode (G.autoBits,Edges.reduced G.indexed G.liveIndex) := by
  rw [preparedCells,Edges.reduced,G.indexed_unit,G.retained_coords]

def tableStart := signBase (Fintype.card E) (Fintype.card ↥(live G.cap))

theorem preparedCells_end :
    COO.height (Fintype.card E)-1 + G.preparedCells.length = G.tableStart := by
  rw [preparedCells_eq,tableStart,signBase_eq]
  change _ + (Sum.inl G.autoBits :: Edges.reducedEnc.encode (Edges.reduced G.indexed G.liveIndex)).length = _
  rw [Edges.reduced_cells,List.length_cons,List.length_cons,List.length_cons,COO.compressed_length]
  omega


structure SignPointers (p q len : ℕ) (s : D) : Prop where
  graph : s.regs 14 = .inl p
  signs : s.regs 2 = .inl q
  size : s.regs 1 = .inl len
  one : s.regs 3 = .inl 1

variable [DecidableEq V]

structure Prepared (s : D)
    (before : ℕ → ℕ ⊕ ℝ := (MatrixAlgorithms.initial G.rawCells).mem) : Prop where
  ptr : SignPointers (COO.height (Fintype.card E)-1) G.tableStart
    (signCount G.autoBits (Fintype.card V)) s
  cells : GenericRAM.OutputsSlice s.mem (COO.height (Fintype.card E)-1) G.preparedCells
  rest : ∀ i, G.tableStart ≤ i → s.mem i = before i

omit [DecidableEq V] in
/-- Normalize and locate the sign buffer in the caller's live memory. -/
theorem prepare_from (src : Source) (x : D)
    (zero : x.regs 0 = .inl 0) (stored : GenericRAM.OutputsSlice x.mem 0 G.rawCells)
    (width : inputWidth G.autoBits (Fintype.card V) (Fintype.card E) ≤ src.width) :
    let b := G.autoBits
    let n := Fintype.card V
    let m := Fintype.card E
    GenericRAM.Algebraic.InputFits src.width G.rawCells ∧
      (Buffer.after prepareSigns signSlots).size < 2^src.width ∧
      ∃ d, GenericRAM.ExecWithin src.width prepareSigns x d
          (71*m+4*b+117) ∧ Buffer.Input src signSlots G.tableStart (signCount b n) d ∧
        G.Prepared d x.mem := by
  let b := G.autoBits
  let n := Fintype.card V
  let m := Fintype.card E
  have hk : Fintype.card ↥(live G.cap) ≤ m := Fintype.card_le_of_injective _ Subtype.val_injective
  have fit := G.normalized_input.sign_fit
  rw [WordRAM.Fits,zero_add] at fit
  obtain ⟨hn,hb,wide,room,size⟩ := input_space hk fit
  have le : 2^inputWidth b n m ≤ 2^src.width := Nat.pow_le_pow_right (by decide) width
  obtain ⟨d,run,addr,ready,arr,rest⟩ := prepareSigns_spec (src := src) (s := x) G.live_selection
    zero stored (hn.trans_le le) (hb.trans_le le) (wide.trans_le le) G.indexed_bits
    (room.trans_le le)
  have start := Edges.graph_fits G.indexed (hn.trans_le le)
    (by
      apply le_trans _ le
      change COO.width m ≤ 2^inputWidth G.autoBits (Fintype.card V) m
      unfold signBase at room
      omega)
  exact ⟨start,size.trans_le le,d,run,ready,⟨addr,ready.base,ready.len,ready.one⟩,
    by rw [G.preparedCells_eq]; exact arr,rest⟩

omit [DecidableEq V] in
theorem prepare_input (src : Source)
    (width : inputWidth G.autoBits (Fintype.card V) (Fintype.card E) ≤ src.width) :
    let b := G.autoBits
    let n := Fintype.card V
    let m := Fintype.card E
    GenericRAM.Algebraic.InputFits src.width G.rawCells ∧
      (Buffer.after prepareSigns signSlots).size < 2^src.width ∧
      ∃ d, GenericRAM.ExecWithin src.width prepareSigns (MatrixAlgorithms.initial G.rawCells) d
          (71*m+4*b+117) ∧ Buffer.Input src signSlots G.tableStart (signCount b n) d ∧
        G.Prepared d :=
  G.prepare_from src _ rfl (initial_slice _) width

theorem input_contract (e : V ≃ Fin (Fintype.card V)) :
    let b := G.autoBits
    let n := Fintype.card V
    let m := Fintype.card E
    let src := inputSource b n m
    let x := MatrixAlgorithms.initial G.rawCells
    let T := inputTime b n m
    GenericRAM.Algebraic.InputFits src.width G.rawCells ∧
    ∃ d, SignPointers (COO.height m-1) G.tableStart (signCount b n) d ∧
      GenericRAM.OutputsSlice d.mem (COO.height m-1) G.preparedCells ∧
      (∀ i, G.tableStart ≤ i → d.mem i = x.mem i) ∧
      Contract (step src inputProgram) (0,x) Random.mean
        (Buffer.Output src signSlots G.tableStart d (signLayout b e)) T (signCount b n) T 0 := by
  let b := G.autoBits
  let n := Fintype.card V
  let m := Fintype.card E
  let src := inputSource b n m
  obtain ⟨start,size,d,run,ready,h⟩ := G.prepare_input src le_rfl
  refine ⟨start,d,h.ptr,h.cells,h.rest,?_⟩
  have c := Buffer.after_contract (signLayout b e) run ready size
  have time : Buffer.time src (signCount b n) = 15*signCount b n+3 := by
    change 15*signCount b n+2+1 = _
    omega
  rw [time] at c
  exact c


def RawOutput (e : V ≃ Fin (Fintype.card V)) (H : ℕ) (y : Exit 24)
    (before : ℕ → ℕ ⊕ ℝ := (MatrixAlgorithms.initial G.rawCells).mem) :=
  let n := signCount G.autoBits (Fintype.card V)
  y.1 = .inl n ∧
  GenericRAM.OutputsSlice y.2.mem (COO.height (Fintype.card E)-1) G.preparedCells ∧
  (∀ u, G.tableStart+n ≤ u → y.2.mem u = before u) ∧
  SignPointers (COO.height (Fintype.card E)-1) G.tableStart n y.2 ∧
  ∃ t : G.Sample, G.Certificate H t ∧ ∀ i j r v,
    y.2.mem (G.tableStart+(signAddr e i j r v).val) = .inl (t i j r v).toNat

theorem Prepared.output {G : Network V E} {w H : ℕ} {wide : 2^1 < 2^w} {d : D}
    {before : ℕ → ℕ ⊕ ℝ} (h₀ : G.Prepared d before) (e : V ≃ Fin (Fintype.card V)) (t : G.Sample) (y : Exit 24)
    (sample : Buffer.Output ⟨.word,w,1,wide⟩ signSlots G.tableStart d (signLayout G.autoBits e) t y)
    (ok : G.Certificate H t) : G.RawOutput e H y before := by
  obtain ⟨ptr,arr,keep⟩ := h₀
  obtain ⟨out,h⟩ := sample
  refine ⟨out,?_,fun u hu => (h.frame u (.inr hu)).trans (keep u (by omega)),
    ⟨(h.reg 14 (by decide) (by decide) (by decide)).trans ptr.graph,
      (h.keep 2 (by simp)).trans ptr.signs,(h.keep 1 (by simp)).trans ptr.size,
      (h.keep 3 (by simp)).trans ptr.one⟩,t,ok,sign_cell e t h⟩
  apply MatrixAlgorithms.keepSlice arr
  intro i hi
  apply h.frame _ (.inl _)
  rw [← G.preparedCells_end]
  exact Nat.add_lt_add_left hi _

theorem sampled_input (e : V ≃ Fin (Fintype.card V)) (H : ℕ) :
    let b := G.autoBits
    let n := Fintype.card V
    let m := Fintype.card E
    let src := inputSource b n m
    let x := (0,MatrixAlgorithms.initial G.rawCells)
    let T := inputTime b n m
    let z := Online.run (step src inputProgram) T x
    GenericRAM.Algebraic.InputFits src.width G.rawCells ∧
    Workspace src inputProgram x T (T+9) ∧
    OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount b n ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (G.RawOutput e H y))) ≤
      1/2^b := by
  obtain ⟨fits,d,ptr,arr,keep,c⟩ := G.input_contract e
  refine ⟨fits,c.coins (G.Certificate H) _ (G.sampled_certificate H) ?_⟩
  exact fun t y sample ok => Prepared.output (G := G) ⟨ptr,arr,keep⟩ e t y sample ok

end GraphAlgorithms.Congestion.Network
