import Algorithms.Graph.Congestion.EngineBalance

/-! Load sink and source balances. Reuse the same stack and keep the source keys for the extraction loop. -/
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

def columns : Code real 65 := .seq (scatterBalance 46 11) (scatterBalance 45 10)
def columnCells (l : LayoutData V E) := balanceCells l l.sources l.buckets

omit [Fintype E] in
theorem columns_spec (space : Space w b l)
    (cb : Column s l.supply Sum.inr (fun _ => 0)) (ct : Column s l.sink Sum.inr (fun _ => 0))
    (one : s.regs 1 = .inl 1) (bs : s.regs 45 = .inl l.sources) (bt : s.regs 46 = .inl l.sinks)
    (stack : s.regs 48 = .inl l.stack) (ptr : s.regs 44 = .inl p)
    (stopT : s.regs 11 = .inl (p+(balanceData l targets).length))
    (stopB : s.regs 10 = .inl (p+(balanceData l targets).length+(balanceData l bals).length))
    (sep : l.scratch ≤ p)
    (room : p+(balanceData l targets).length+(balanceData l bals).length < 2^w)
    (input : OutputsSlice s.mem p (balanceData l targets ++ balanceData l bals)) :
    ∃ t, ExecWithin w columns s t ((live targets).card*10+3+((live bals).card*10+3)) ∧
      Column t l.supply Sum.inr bals ∧ Column t l.sink Sum.inr targets ∧
      Stack.Holds (Machine.leaf l.tree) t 49 l.stack (balanceStack bals) ∧
      RAMLib.Frame (M := real) balanceRegs (columnCells l) s t := by
  obtain ⟨dataT,dataB⟩ := splitCells input
  have order := space.order
  have active := space.active
  obtain ⟨m,et,ct,_,pos,ht⟩ := scatterBalance_spec space targets l.sinks l.buckets 46 11
    (by decide) ct space.second (by omega) sep one bt stack ptr stopT (by omega) dataT
  have prev := cb.frame ht (fun i => by
    have := space.first i
    simp [balanceCells]; omega)
  obtain ⟨t,eb,cb,keys,_,hb⟩ := scatterBalance_spec space bals l.sources l.sinks 45 10
    (by decide) prev space.first (by omega) (by omega)
    ((ht.reg 1 (by simp [balanceRegs])).trans one) ((ht.reg 45 (by simp [balanceRegs])).trans bs)
    ((ht.reg 48 (by simp [balanceRegs])).trans stack) pos
    ((ht.reg 10 (by simp [balanceRegs])).trans stopB) room
    (RAMLib.Algebraic.Record.keepSlice dataB (fun j lo _ => ht.mem _ (by simp [balanceCells]; omega)))
  refine ⟨t,et.seq eb,cb,ct.frame hb ?_,keys,RAMLib.Frame.trans (ht.mono (Set.Subset.refl _) ?_) (hb.mono (Set.Subset.refl _) ?_)⟩
  · intro i
    have := space.second_range i
    simp [balanceCells]
    unfold LayoutData.sink at *
    omega
  all_goals
    rintro j (⟨lo,hi⟩|mem)
    · exact .inl ⟨by omega,by omega⟩
    exact .inr mem

end GraphAlgorithms.Congestion.Network.Extractor
