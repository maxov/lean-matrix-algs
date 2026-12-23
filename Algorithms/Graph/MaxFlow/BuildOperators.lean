import Algorithms.Graph.MaxFlow.Operator

/-! Assemble both operators directly from the three input pages of the
balance solver. One pass per COO array, with no extra scratch page.
Costs include both builds and include the explicit zero records. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
open MatrixAlgorithms Kernel MatrixAlgorithms.Workspace Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open LevelOrder RAMLib RAMLib.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {u : V} {w a : ℕ} {s t : Machine}
  {i j : Page} {z : Workspace.Slot}
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)

theorem source (h : Layout E ps w a) (G : Network V E) (u : V) (off : 2 < j) :
    COO.Generate.Source w Z (base a j) (base a j+a) (Loaded G ps u a) fixed := by
  have fit := h.records.trans h.wide_stride
  unfold COO.height at fit
  refine ⟨fun k hk => ⟨hk.1,fun e => hk.2 (e.symm ▸ (by decide : (10 : Reg) ∈ work))⟩,
    by decide,h.room _,by omega,fun _ src => ⟨src.regs.one,src.len⟩,?_⟩
  intro d t src keep rest
  have step (p : Page) (hp : p < j) (l) (hl : l < base a p+a) :=
    rest l (.inl (hl.trans_le (apart _ hp)))
  refine ⟨⟨(keep 1 (by decide) (by decide)).trans src.regs.one,
    (keep 16 (by decide) (by decide)).trans src.regs.stride,
    (keep 17 (by decide) (by decide)).trans src.regs.left,
    (keep 18 (by decide) (by decide)).trans src.regs.right,
    (keep 19 (by decide) (by decide)).trans src.regs.weight,
    (keep 20 (by decide) (by decide)).trans src.regs.owner⟩,
    (keep 15 (by decide) (by decide)).trans src.num,(keep 2 (by decide) (by decide)).trans src.len,
    (keep 21 (by decide) (by decide)).trans src.seed,
    Record.keepSlice src.graph ?_,Record.keepSlice src.labels ?_,?_⟩
  · intro k _ hk
    rw [Graph.cells,COO.triples_length] at hk
    exact step 2 off _ (hk.trans (Nat.add_lt_add_left h.graph _))
  · intro k _ hk
    rw [Balance.owner_length,Fintype.card_fin] at hk
    exact step 1 (lt_trans (by decide) off) _ (hk.trans (Nat.add_lt_add_left h.labels _))
  intro k
  exact (step 0 (lt_trans (by decide) off) _ (Nat.add_lt_add_left (k.isLt.trans h.costs) _)).trans
    (src.costs k)

def args (z : Workspace.Slot) (j : Page) : List (Reg × Workspace.Slot) :=
  [(1,33),(2,z),(4,slot j),(15,35),(16,50),(17,56),(18,58),(19,59),(20,slot 1),(21,slot 0)]

def build (ab : Bool) (z : Workspace.Slot) (j : Page) : Workspace.Program :=
  Registers.invokeWith (args z j) (COO.Generate.program parse columns (values ab))

structure Ready (G : Network V E) (ps : List (V → V)) (u : V) (w a : ℕ) (z : Workspace.Slot)
    (s : Machine) : Prop where
  ready : Workspace.Ready w a s
  edges : Balance.EdgeData G a s
  step : get s 50 = .inl (Fintype.card V+1)
  count : get s z = .inl (Fintype.card (BoxSimplex.Slot E ps))
  owners : Workspace.Packed a s 1 (Balance.ownerCells (tests ps) u (layers ps))
  costs : Stored a s 0 (G.seedCosts (tests ps) u)
  room : COO.height (Fintype.card (BoxSimplex.Slot E ps)) < a
  signed : Fintype.card (Signed ps) < a

theorem Ready.layout (h : Ready G ps u w a z s) : Layout E ps w a := by
  have g := h.edges.graph.size
  rw [Graph.cells,COO.triples_length] at g
  have n := h.owners.size
  rw [Balance.owner_length,Fintype.card_fin] at n
  exact ⟨h.ready.room,by have := h.ready.fit; omega,g,n,h.costs.size,h.room,h.signed⟩

theorem Ready.keep (h : Ready G ps u w a z s) (f : Changed a s t j) (off : 2 < j) :
    Ready G ps u w a z t :=
  ⟨f.ready h.ready,⟨f.packed h.edges.graph off.ne,h.edges.addr.keep f,h.edges.size⟩,
    (congrFun f.regs _).trans h.step,(congrFun f.regs _).trans h.count,
    f.packed h.owners (lt_trans (by decide) off).ne,
    f.vector h.costs (lt_trans (by decide) off).ne,h.room,h.signed⟩

theorem build_spec (h : Ready G ps u w a z s) (ab : Bool) (off : 2 < j) :
    ∃ t, ExecWithin w (build ab z j) s t (10+(Z*86+18)) ∧
      SparsePage a t j (orderedTable G ps ab) ∧ Changed a s t j := by
  let P (mem : ℕ → ℕ ⊕ ℝ) := OutputsSlice mem (base a j) (COO.triplesEnc.encode (data G ps ab).triples)
  suffices ∃ t, ExecWithin w (build ab z j) s t (10+(Z*86+18)) ∧ P t.mem ∧ Changed a s t j by
    obtain ⟨t,run,ans,fr⟩ := this
    exact ⟨_,run,.reordered (permutation ps) ⟨by rw [COO.triples_length]; exact h.room,ans⟩,fr⟩
  unfold build
  apply page_spec P h.ready (by simp only [args,List.map_cons,List.map_nil]; decide)
  intro d mem setup
  have addr := h.edges.addr
  simp only [args,List.map_cons,List.map_nil,List.cons.injEq,h.ready.one,h.ready.ptr,h.count,h.step,
    addr.count,addr.row,addr.col,addr.value] at setup
  obtain ⟨one,len,dst,num,stride,left,right,value,owners,costs,_⟩ := setup
  have loaded : Loaded G ps u a d :=
    ⟨⟨one,stride,left,right,value,owners⟩,num,len,costs,by rw [mem]; exact h.edges.graph.data,
      by rw [mem]; exact h.owners.data,fun k => (congrFun mem _).trans (h.costs.data k)⟩
  have l := h.layout
  obtain ⟨t,go,out,rest⟩ := COO.Generate.program_spec (A := data G ps ab) (source l G u off)
    (row_spec l ab u G) (column_spec l ab u G) (weight_spec l ab u G)
    loaded dst (Nat.add_le_add_left h.room.le _)
  exact ⟨_,go,out,fun k hk => rest k (by have := h.room; omega)⟩

def buildBoth (z : Workspace.Slot) (i j : Page) : Workspace.Program :=
  .seq (build false z i) (build true z j)

theorem buildBoth_spec (h : Ready G ps u w a z s) (off : 2 < i) (lt : i < j) :
    ∃ t, ExecWithin w (buildBoth z i j) s t (56+688*ps.length*Fintype.card E) ∧
      SparsePage a t i (orderedTable G ps false) ∧ SparsePage a t j (orderedTable G ps true) ∧
      ∃ d, Changed a s d i ∧ Changed a d t j := by
  obtain ⟨d,run,first,f⟩ := build_spec h false off
  obtain ⟨t,go,second,g⟩ := build_spec (h.keep f off) true (off.trans lt)
  refine ⟨_,(run.seq go).mono ?_,first.keep (fun r => g.packed r lt.ne),second,_,f,g⟩
  rw [BoxSimplex.records]
  exact le_of_eq (by ring)

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
