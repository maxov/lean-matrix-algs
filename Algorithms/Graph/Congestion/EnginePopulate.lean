import Algorithms.Graph.Congestion.EngineColumns

/-! Construct the flow-dependent part of the initial machine state from three sparse vectors. -/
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

def populate : Code real 65 := .seq scatterEdges columns

def recordsIn (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ) :=
  edgeData G l f ++ (balanceData l targets ++ balanceData l bals)

def fillCost (bals targets : V → ℝ) (f : E → ℝ) :=
  (live f).card*22+2+((live targets).card*10+3+((live bals).card*10+3))

theorem blank (input : Input G l 0 0 0 (part s)) (f : E → ℝ) : Staged G l f [] s := by
  have empty : live (0 : E → ℝ) = ∅ := by ext; simp
  have h := input.queues
  simp only [pool,links,empty,Finset.toList_empty,Buckets.group,Buckets.pointers] at h
  exact ⟨fun _ => trivial,h.heads,h.links,h.tags,h.values⟩

theorem populate_spec
    (initial : Ready G w b l (G.startEngine 0 0 0) (Index.init (fun _ => 0)) (part s) l.output)
    (st : Staged G l f [] s) (ret : s.regs 64 = .inl (l.output-1)) (ptr : s.regs 44 = .inl p)
    (stopE : s.regs 9 = .inl (p+(edgeData G l f).length))
    (stopT : s.regs 11 = .inl (p+(edgeData G l f).length+(balanceData l targets).length))
    (stopB : s.regs 10 = .inl (p+(recordsIn G l bals targets f).length))
    (sep : l.scratch ≤ p) (room : p+(recordsIn G l bals targets f).length < 2^w)
    (input : OutputsSlice s.mem p (recordsIn G l bals targets f)) :
    ∃ t, ExecWithin w populate s t (fillCost bals targets f) ∧
      Ready G w b l (G.startEngine bals targets f) (Index.init (fun _ => 0)) (part t) l.output ∧
      t.regs 64 = .inl (l.output-1) := by
  have space := initial.space
  have order := space.order
  have active := space.active
  obtain ⟨edges,vals⟩ := splitCells input
  simp only [recordsIn,List.length_append,← Nat.add_assoc] at stopB room
  obtain ⟨m,e,qs,pos,he⟩ := scatterEdges_spec space st initial.one initial.fixed.buckets
    initial.fixed.zero ptr stopE (by omega) (by omega) edges
  have same (i : Fin 65) (hi : i.val < 3 ∨ 8 < i.val ∧ i ≠ 44) : m.regs i = s.regs i :=
    he.reg i (by simp [edgeRegs]; omega)
  have cb : Column s l.supply Sum.inr (fun _ => 0) := initial.supply
  have ct : Column s l.sink Sum.inr (fun _ => 0) := initial.sink
  obtain ⟨t,c,supply,sink,keys,hc⟩ := columns_spec space (bals := bals) (targets := targets)
    (cb.frame he (fun v => by have := space.first v; simp; omega))
    (ct.frame he (fun v => by have := space.second v; simp; omega))
    ((same 1 (by decide)).trans initial.one)
    ((same 45 (by decide)).trans initial.fixed.supply)
    ((same 46 (by decide)).trans initial.fixed.sink)
    ((same 48 (by decide)).trans initial.fixed.stack) pos
    ((same 11 (by decide)).trans stopT) ((same 10 (by decide)).trans stopB) (by omega) room
    (RAMLib.Algebraic.Record.keepSlice vals (fun n lo _ => he.mem n (by simp; omega)))
  have regs (i : Fin 65) (hi : i.val < 3 ∨ 8 < i.val ∧ i ≠ 44 ∧ i ≠ 49) :
      t.regs i = s.regs i := (hc.reg i (by simp [balanceRegs]; omega)).trans (same i (by omega))
  have keep (i : Fin 64) (hi : reserved i ∨ 45 ≤ i.val ∧ i.val ≤ 48 ∨
      i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 62) : (part t).regs i = (part s).regs i := by
    apply regs (low i)
    simp [reserved,low,RAMLib.Registers.initial,Fin.ext_iff] at hi ⊢
    omega
  refine ⟨t,e.seq c,⟨space,external initial.forest ?_ (fun i hi => keep i (.inl hi)),
    initial.fixed.keep (fun i hi => keep i (by tauto)),supply,sink,
    qs.keep space ?_,⟨keys.cursor,keys.cells.keep (fun _ _ _ => rfl)⟩,?_,(keep 50 (by right; decide)).trans initial.output,
    le_rfl⟩,(regs 64 (by decide)).trans ret⟩
  · intro j hj
    exact (hc.mem j (by simp [columnCells,balanceCells]; omega)).trans
      (he.mem j (by simp; omega))
  · intro j lo hi
    exact hc.mem j (by simp [columnCells,balanceCells]; omega)
  simp only [startEngine,Finset.length_toList]
  exact (Nat.add_le_add_left (Finset.card_le_univ _) _).trans active

end GraphAlgorithms.Congestion.Network.Extractor
