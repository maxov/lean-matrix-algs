import Algorithms.Graph.MaxFlow.Endpoints

/-! Read the graph, the level labels and the previously computed cut
capacities to generate one sparse operator. No lookup table depends on
the terminal pair except the ignored singleton row. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
open MatrixAlgorithms Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open LevelOrder MatrixAlgorithms.Workspace
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {u : V} {w a : ℕ} {s t : D}
local notation "R" => Fintype.card E
local notation "N" => Fintype.card V

structure Layout (E : Type) [Fintype E] (ps : List (V → V)) (w a : ℕ) : Prop where
  room : ∀ j, base a j+a < 2^w
  wide : 4 < 2^w
  graph : COO.height (Fintype.card E) < a
  labels : (ps.length+1)*((Fintype.card V)+1) < a
  costs : (Fintype.card (Option (Fin ps.length × V))) < a
  records : COO.height (Fintype.card (BoxSimplex.Slot E ps)) < a
  signed : Fintype.card (Signed ps) < a

structure Loaded (G : Network V E) (ps : List (V → V)) (u : V) (a : ℕ) (s : D) : Prop where
  regs : Pointers s (base a 1) (base a 2+1) (base a 2+COO.columns (Fintype.card E))
    (base a 2+COO.weights (Fintype.card E)) ((Fintype.card V)+1)
  num : s.regs 15 = .inl (Fintype.card E)
  len : s.regs 2 = .inl (Fintype.card (BoxSimplex.Slot E ps))
  seed : s.regs 21 = .inl (base a 0)
  graph : OutputsSlice s.mem (base a 2) G.indexed.cells
  labels : OutputsSlice s.mem (base a 1) (Balance.ownerCells (tests ps) u (layers ps))
  costs : Holds s (base a 0) (G.seedCosts (tests ps) u)

omit [DecidableEq V] in
theorem Layout.wide_stride (h : Layout E ps w a) : a < 2^w := by
  have := h.room 0
  omega

theorem Loaded.parse (h : Layout E ps w a) (src : Loaded G ps u a s)
    (e : E) (i : Fin ps.length) (b d : Bool) (idx : s.regs 3 = .inl (position ps (e,i,b,d)).val) :
    ∃ t, Exec w parse s t 8 ∧ Index t i.val (Fintype.equivFin E e).val b d ∧ Stable s t := by
  have size := h.graph.trans h.wide_stride
  have fit := h.records.trans h.wide_stride
  have := (position ps (e,i,b,d)).isLt
  unfold COO.height at size fit
  exact parse_spec h.wide (by omega) (by omega) (Fintype.equivFin E e).isLt
    (position_val ps e i b d) idx src.num

def locate : Block := .seq parse (.seq gather choose)

theorem Loaded.locate (h : Layout E ps w a) (src : Loaded G ps u a s)
    (e : E) (i : Fin ps.length) (b d : Bool) (idx : s.regs 3 = .inl (position ps (e,i,b,d)).val) :
    ∃ t, Exec w locate s t 24 ∧ Chosen t (label ps i (G.src e)).val
      (label ps i (G.dst e)).val b d (G.cap e) ∧ Stable s t := by
  obtain ⟨l,run,index,f⟩ := src.parse h e i b d idx
  have edges := (COO.unpack_arrays (s := l) (A := G.indexed.coords)
    (p := base a 2) (by rw [f.mem_eq]; exact src.graph)).2
  have owners : OutputsSlice l.mem (base a 1) (Balance.ownerCells (tests ps) u (layers ps)) := by
    rw [f.mem_eq]; exact src.labels
  let j := Fintype.equivFin E e
  have row := edges.row j
  have col := edges.col j
  have cap := edges.weight j
  simp only [Graph.coords,indexed,indexedBy,j,Equiv.symm_apply_apply] at row col cap
  have cell (v : V) := (label ps i v).isLt.trans (h.costs.trans h.wide_stride)
  have er := h.graph
  unfold COO.height COO.weights COO.columns at er
  have := h.room 2
  have := h.room 1
  have sz := h.labels
  have room : base a 1+(N+1)*(i.val+1)+(N+1) < 2^w := by
    rw [Nat.add_assoc,← Nat.mul_succ,Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left
      ((Nat.mul_le_mul_right (N+1) (show i.val+2 ≤ ps.length+1 by omega)).trans sz.le) _)
      (h.room 1)
  have len : i.val+1 < 2^w := by
    have le := Nat.le_mul_of_pos_right (ps.length+1) (Nat.succ_pos N)
    exact lt_trans (Nat.succ_lt_succ i.isLt) ((le.trans_lt sz).trans h.wide_stride)
  have := j.isLt
  obtain ⟨m,reads,pair,g⟩ := gather_spec index (src.regs.keep f) room len
    (by omega) (by unfold COO.columns; omega) (by unfold COO.weights COO.columns; omega)
    (Nat.lt_succ_of_lt (Fintype.equivFin V (G.src e)).isLt)
    (Nat.lt_succ_of_lt (Fintype.equivFin V (G.dst e)).isLt)
    (cell _) (cell _) row col cap (label_at owners i _) (label_at owners i _)
  obtain ⟨t,select,chosen,k⟩ := pair.select (by omega : 1 < 2^w)
    (src.regs.keep (f.trans g)).one (cell _) (cell _)
  exact ⟨_,run.seq (reads.seq select),chosen,(f.trans g).trans k⟩

abbrev fixed (j : Reg) := j ≠ 3 ∧ j ∉ work

theorem Stable.done (f : Stable s t) {j : ℕ} (idx : s.regs 3 = .inl j) :
    t.regs 3 = .inl j ∧ (∀ v, fixed v → t.regs v = s.regs v) ∧ t.mem = s.mem :=
  ⟨(f.reg 3 (by decide)).trans idx,fun v h => f.reg v h.2,f.mem_eq⟩

theorem row_spec (h : Layout E ps w a) (ab : Bool) (u : V) (G : Network V E) :
    COO.Generate.Entry w (Loaded G ps u a) fixed (fun k => .inl ((data G ps ab).row k).val)
      parse 8 := by
  refine ⟨fun i => decide_eq_true (((data G ps ab).row i).isLt.trans ?_),rfl,?_⟩
  · have := h.graph.trans h.wide_stride
    unfold COO.height at this
    omega
  intro j s src idx
  obtain ⟨⟨e,i,b,d⟩,rfl⟩ := (position ps).surjective j
  obtain ⟨t,run,index,f⟩ := src.parse h e i b d idx
  rw [row]
  exact ⟨_,run,index.row,Stable.done f idx⟩

def columns : Block := .seq locate signedColumn

theorem column_spec (h : Layout E ps w a) (ab : Bool) (u : V) (G : Network V E) :
    COO.Generate.Entry w (Loaded G ps u a) fixed (fun k => .inl ((data G ps ab).col k).val)
      columns 27 := by
  have fit (j) := ((data G ps ab).col j).isLt.trans (h.signed.trans h.wide_stride)
  refine ⟨fun j => decide_eq_true (fit j),rfl,?_⟩
  intro j s src idx
  obtain ⟨⟨e,i,b,d⟩,rfl⟩ := (position ps).surjective j
  obtain ⟨t,run,out,f⟩ := src.locate h e i b d idx
  have key : t.regs 8 = .inl (label ps i (if d then G.src e else G.dst e)).val := by
    cases d <;> exact out.key
  have small := (label ps i (if d then G.src e else G.dst e)).isLt.trans
    (h.costs.trans h.wide_stride)
  have pos : 1 ≤ (label ps i (if d then G.src e else G.dst e)).val := by rw [label_val]; omega
  have size := fit (position ps (e,i,b,d))
  rw [col] at size ⊢
  obtain ⟨v,go,ans,g⟩ := signedColumn_spec (by have := h.wide; omega : 2 < 2^w) pos small size
    (src.regs.keep f).one key out.sign out.two
  exact ⟨_,run.seq go,ans,Stable.done (f.trans g) idx⟩

def values (ab : Bool) : Block := .seq locate (signedWeight ab)

theorem weight_spec (h : Layout E ps w a) (ab : Bool) (u : V) (G : Network V E) :
    COO.Generate.Entry w (Loaded G ps u a) fixed (fun k => .inr ((data G ps ab).value k))
      (values ab) 36 := by
  refine ⟨fun _ => rfl,by cases ab <;> rfl,?_⟩
  intro j s src idx
  obtain ⟨⟨e,i,b,d⟩,rfl⟩ := (position ps).surjective j
  obtain ⟨t,run,out,f⟩ := src.locate h e i b d idx
  let v := if d then G.src e else G.dst e
  have key : t.regs 8 = .inl (label ps i v).val := by
    simp only [v]; cases d <;> exact out.key
  have small (x) := (label ps i x).isLt.trans (h.costs.trans h.wide_stride)
  have size : base a 0 + (label ps i v).val < 2^w :=
    Nat.lt_trans (Nat.add_lt_add_left ((label ps i v).isLt.trans h.costs) _) (h.room 0)
  have seed := (f.reg 21 (by decide)).trans src.seed
  have atCost := (congrFun f.mem_eq _).trans (src.costs (label ps i v))
  have := h.wide
  obtain ⟨m,go,ans,g⟩ := signedWeight_spec ab (by omega : 1 < 2^w) (small _) (small _)
    size seed key atCost out.cap out.left out.right out.sign out.endpoint
  rw [weight G ps ab u]
  exact ⟨_,run.seq go,ans,Stable.done (f.trans g) idx⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Entries
