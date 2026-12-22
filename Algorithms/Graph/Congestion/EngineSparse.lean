import Algorithms.Graph.Congestion.EnginePopulate

/-! Sparse input format. A fixed workspace for the graph is followed by three end pointers, signed edge records, then sink and source pairs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : Full} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def limits (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ) :
    List (ℕ ⊕ ℝ) :=
  let p := l.scratch+17
  let j := p+(edgeData G l f).length
  [.inl j,.inl (j+(balanceData l targets).length),.inl (p+(recordsIn G l bals targets f).length)]

def sparseEntry (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) : Cslib.GenericRAM.State real 65 :=
  Header.entry 65 (image G l 0 0 0) l.scratch (args l b (live (0 : V → ℝ)).card)
    (limits G l bals targets f ++ recordsIn G l bals targets f)

def loadSparse : Code real 65 :=
  .seq loadInput (.seq (RAMLib.Algebraic.Record.read 44 1 [9,11,10]) populate)

theorem record_count (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ) :
    (recordsIn G l bals targets f).length ≤ 4*(Fintype.card V+Fintype.card E) := by
  have := Finset.card_le_univ (live f)
  have := Finset.card_le_univ (live bals)
  have := Finset.card_le_univ (live targets)
  rw [recordsIn,List.length_append,List.length_append,edge_length,balance_length,balance_length]
  omega

def SparseInput (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) (x : Full) :=
  Header.Resident 0 (image G l 0 0 0) l.scratch (args l b (live (0 : V → ℝ)).card)
    (limits G l bals targets f ++ recordsIn G l bals targets f) x

theorem loadSparse_resident {x : Full} (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (wide : 2*b+10 ≤ w) (space : Space w b (layout b vertices edges))
    (room : (layout b vertices edges).scratch+17+
      (recordsIn G (layout b vertices edges) bals targets f).length < 2^w)
    (resident : SparseInput G (layout b vertices edges) b bals targets f x) :
    let l := layout b vertices edges
    ∃ t, ExecWithin w loadSparse x t
      (33+(6+fillCost bals targets f)) ∧
      Ready G w b l (G.startEngine bals targets f) (Index.init (fun _ => 0)) (part t) l.output ∧
      t.regs 64 = .inl (l.output-1) := by
  let l := layout b vertices edges
  change Space w b l at space
  change l.scratch+17+(recordsIn G l bals targets f).length < 2^w at room
  obtain ⟨z,boot,ready,ret,input,cursor,buf⟩ := loadResident G 0 0 0 vertices edges
    space.size wide space (by change l.scratch+14 < _; omega) resident
  have valid : RAMLib.Algebraic.Record.Valid w (limits G l bals targets f) := by
    simp only [recordsIn,List.length_append] at room
    simp [RAMLib.Algebraic.Record.Valid,admissible,limits,recordsIn]; omega
  obtain ⟨head,records⟩ := RAMLib.Algebraic.Record.unpack (args := limits G l bals targets f) buf
  obtain ⟨m,read,advance,vals,keep,mem⟩ := RAMLib.Algebraic.Record.read_spec [9,11,10] cursor
    (show z.regs 1 = _ from ready.one) (by decide) (by decide) (by decide) (by decide)
    (by change l.scratch+14+3 < 2^w; omega) rfl head valid
  have regs (i : Fin 64) (hi : reserved i ∨ 45 ≤ i.val ∧ i.val ≤ 52 ∨ i = 62) :
      (part m).regs i = (part z).regs i := by
    apply keep (low i) <;> simp [reserved,low,RAMLib.Registers.initial,Fin.ext_iff] at hi ⊢ <;> omega
  have init := ready.frame (external (t := part m) ready.forest
    (fun j _ => congrFun mem j) (fun i hi => regs i (.inl hi)))
    (fun i hi => regs i (.inr hi)) (fun j _ _ => congrFun mem j)
  have stage : Staged G l f [] m :=
    BucketTable.Holds.keep (blank input f) space.pool (fun j _ _ => congrFun mem j)
  simp only [limits,List.map_cons,List.map_nil,List.cons.injEq] at vals
  have tail : OutputsSlice m.mem (l.scratch+17) (recordsIn G l bals targets f) := by
    rw [mem]; exact records
  obtain ⟨t,e,h,ptr⟩ := populate_spec (p := l.scratch+17) init stage
    ((keep 64 (by decide) (by decide)).trans ret) advance vals.1 vals.2.1 vals.2.2.1
    (Nat.le_add_right ..) room tail
  exact ⟨t,boot.within.seq (read.within.seq e),h,ptr⟩

theorem loadSparse_spec (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (wide : 2*b+10 ≤ w) (space : Space w b (layout b vertices edges))
    (room : (layout b vertices edges).scratch+17+
      (recordsIn G (layout b vertices edges) bals targets f).length < 2^w) :
    let l := layout b vertices edges
    ∃ t, ExecWithin w loadSparse (sparseEntry G l b bals targets f).data t
      (33+(6+fillCost bals targets f)) ∧
      Ready G w b l (G.startEngine bals targets f) (Index.init (fun _ => 0)) (part t) l.output ∧
      t.regs 64 = .inl (l.output-1) := by
  exact loadSparse_resident G bals targets f vertices edges wide space room
    (Header.resident (space.start.2.1.trans_le space.start.1))

end GraphAlgorithms.Congestion.Network.Extractor
