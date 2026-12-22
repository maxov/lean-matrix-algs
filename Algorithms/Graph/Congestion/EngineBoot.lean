import Algorithms.Graph.Congestion.EngineHeader

/-! Restore the forest, initialize the balance and queue cursors, and reserve a separate register for the output header. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

theorem loadResident {tail : List (ℕ ⊕ ℝ)} {x : Full} (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (size : Fintype.card V < 2^b) (wide : 2*b+10 ≤ w) (space : Space w b (layout b vertices edges))
    (room : (layout b vertices edges).scratch + 14 < 2^w)
    (h : Header.Resident 0 (image G (layout b vertices edges) bals targets f)
      (layout b vertices edges).scratch (args (layout b vertices edges) b (live bals).card) tail x) :
    let l := layout b vertices edges
    let a := G.startEngine bals targets f
    ∃ z, Exec w loadInput x z 33 ∧
      Ready G w b l a a.index (part z) l.output ∧ z.regs 64 = .inl (l.output-1) ∧
      Input G l bals targets f (part z) ∧ z.regs 44 = .inl (l.scratch+14) ∧
      OutputsSlice z.mem (l.scratch+14) tail := by
  let l := layout b vertices edges
  change Space w b l at space
  have low := space.start
  have valid := header_valid G bals targets f space rfl
  obtain ⟨s,run,zero,one,regs,mem,dataIn,cursor⟩ := Header.load_resident (zero := (0 : Fin 65))
    (one := 1) (ptr := 44) (save := 6) (less := fun x y : ℝ => some (decide (x < y)))
    (is := [2,12,20,24,45,46,47,48,49,50,51,52,64])
    room rfl valid (by decide) h
  simp only [args,List.map_cons,List.map_nil,List.cons.injEq] at regs
  obtain ⟨stride,log,base,stack,src,sink,pool,start,top,out,scratch,ans,ret,_⟩ := regs
  have bound : l.tree.buffer b ≤ l.forest := Nat.le_add_right ..
  change l.scratch + 14 < 2^w at room
  have cp := exec_copy (dst := 22) log (by omega : l.tree.buffer b < 2^w)
  let z := (s.set 22 (.inl (l.tree.buffer b))).set 62 (.inr 0)
  have load : Exec w loadInput x z 33 :=
    run.seq (cp.seq exec_zero)
  have init := Machine.initial_store vertices size wide (fun _ => 0) (fun _ => none) none
  have before (j : ℕ) (hj : j < l.start) :
      (core (part z)).mem j = (PathStore.input l.tree b (fun _ => 0) (fun _ => none) none).mem j :=
    (mem j (hj.trans_le low.1)).trans (ite_eq_left hj)
  have live : PathStore.Live w b l.tree (Index.init (fun _ => 0)).paths (core (part z)) l.forest := by
    refine init.live.outside (fun j hj => before j ?_) ?_
    · change j < l.forest at hj
      omega
    intro i hi
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 ∨ i = 24 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact zero
    · exact one
    · exact stride
    · exact log
    · exact base
    · rfl
    exact stack
  have forest : ForestState w b l (Index.init (fun _ => 0)) (part z) :=
    ⟨live,init.space,fun x => (before _ (PathStore.link_below l.tree l.forest x)).trans (init.links x)⟩
  have input := of_image (s := part z) space (G := G) (bals := bals) (targets := targets) (f := f) mem
  have len := Finset.card_le_univ (Network.live bals)
  refine ⟨z,load,⟨space,forest,⟨src,sink,pool,start,scratch,ans,rfl⟩,input.supply,input.sink,
    ⟨_,input.queues⟩,⟨?_,input.stack⟩,?_,out,le_rfl⟩,ret,input,cursor,dataIn⟩
  · simp only [startEngine,balanceStack_length]; exact top
  simp only [startEngine,balanceStack_length]
  exact (Nat.add_le_add_left len _).trans space.active

theorem loadWithData (tail : List (ℕ ⊕ ℝ)) (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (size : Fintype.card V < 2^b) (wide : 2*b+10 ≤ w) (space : Space w b (layout b vertices edges))
    (room : (layout b vertices edges).scratch + 14 < 2^w) :
    let l := layout b vertices edges
    let a := G.startEngine bals targets f
    ∃ z, Exec w loadInput (Header.entry 65 (image G l bals targets f) l.scratch
      (args l b (live bals).card) tail).data z 33 ∧
      Ready G w b l a a.index (part z) l.output ∧ z.regs 64 = .inl (l.output-1) ∧
      Input G l bals targets f (part z) ∧ z.regs 44 = .inl (l.scratch+14) ∧
      OutputsSlice z.mem (l.scratch+14) tail := by
  exact loadResident G bals targets f vertices edges size wide space room
    (Header.resident (space.start.2.1.trans_le space.start.1))

theorem loadInput_spec (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (size : Fintype.card V < 2^b) (wide : 2*b+10 ≤ w) (space : Space w b (layout b vertices edges))
    (room : (layout b vertices edges).scratch + 14 < 2^w) :
    let l := layout b vertices edges
    let a := G.startEngine bals targets f
    ∃ z, Exec w loadInput (entry G l b bals targets f).data z 33 ∧
      Ready G w b l a a.index (part z) l.output ∧ z.regs 64 = .inl (l.output-1) := by
  obtain ⟨z,e,r,ptr,_⟩ := loadWithData [] G bals targets f vertices edges size wide space room
  exact ⟨z,e,r,ptr⟩

end GraphAlgorithms.Congestion.Network.Extractor
