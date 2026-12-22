import Algorithms.Matrix.Indexed.OwnerTable
import Algorithms.Graph.FairFlow.BuildInput

/-! Compute the seed matrix from the same owner labels used for
boundary costs. Two signed entries correspond to one ordinary
membership. The seed matrix also contains a singleton. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.COO MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : Network V E} {C : I → Finset V} {o : Layered C J} {u : V}
    {N w : ℕ} {s : Machine}

def seedBlock : Block :=
  .seq (.seq (.op (.const 14 (.word 2))) <| .seq (.op (.alu .wordDiv 13 ![13,14]))
    (.op (.alu .wordAdd 13 ![13,1]))) Owner.table

def seedArgs : List (Reg × Slot) :=
  [(1,33),(2,34),(4,slot 5),(7,48),(9,63),(11,38),(12,slot 7),(13,55)]

def makeSeed : Workspace.Program := invokeWith seedArgs seedBlock

theorem makeSeed_spec (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (h : Tables G C o u (stride N) s)
    (vertices : get s 34 = .inl (Fintype.card V))
    (rows : get s 63 = .inl (Fintype.card (Option I))) (unit : get s 38 = .inr 1) :
    ∃ t, ExecWithin w makeSeed s t (G.ownerTime (Fintype.card J+1)) ∧
      SparsePage (stride N) t 5 (seedTable C u) ∧ Changed (stride N) s t 5 := by
  let a := stride N
  let ls := owners (costLayers C u o)
  have len : ls.length = Fintype.card J+1 := by simp [ls,owners]
  have entries : (ls.flatMap Layered.coordinates).length = 1+testEntries C := by
    change (seedPositions o u).length = _
    obtain ⟨_,eq⟩ := seedPositions_order o u
    rw [eq,List.length_ofFn,seed_size]
  have size : (Owner.cells ls).length < a := by
    have := dim.entries
    have := dim.pos
    rw [Owner.cells_length,entries]
    unfold a stride; omega
  let P := fun mem => OutputsSlice mem (base a 5) (Owner.cells ls)
  have call : ∀ d : D, d.mem = s.mem →
      seedArgs.map (fun z => d.regs z.1) = seedArgs.map (fun z => get s z.2) →
      ∃ e, ExecWithin w seedBlock d e (3+3*(ls.length*(Fintype.card V*10+7)+5)) ∧
        P e.mem ∧ UnchangedOutside d e (base a 5) a := by
    intro d mem regs
    simp only [seedArgs,List.map_cons,List.map_nil,List.cons.injEq,ready.one,ready.ptr,
      vertices,rows,unit,h.layerEnd,h.count] at regs
    obtain ⟨one,m,dest,stop,n,field,src,count,_⟩ := regs
    have cap := ready.fit
    have lo := ready.room 5
    have hi := ready.room 7
    have apart : base a 5+a ≤ base a 7 := Workspace.apart a (by decide : (5 : Page) < 7)
    have limit := h.labels.size
    change (ls.flatMap Boundary.labels).length < a at limit
    have small : Fintype.card (Option I) < 2^w := by
      have := dim.rows
      rw [Fintype.card_option]; unfold stride at cap; omega
    have num : nz C < 2^w := by
      have := dim.entries
      rw [nz,balance_size]; unfold stride at cap; omega
    have two : 2 < 2^w := by omega
    have plus : nz C/2+1 < 2^w := by omega
    have init := exec_word (s := d) (dst := 14) two
    let f := d.set 14 (.inl 2)
    have half := exec_wordDiv (s := f) (a := 13) (b := 14) (dst := 13) count rfl num two (by decide)
    let g := f.set 13 (.inl (nz C/2))
    have add := exec_wordAdd (x := g) (dst := 13) (a := 13) (b := 1) rfl one plus
    let j := g.set 13 (.inl (nz C/2+1))
    have eq : nz C/2+1 = (ls.flatMap Layered.coordinates).length := by
      rw [entries,nz,balance_size]; omega
    have input : Owner.Input ls (base a 7) (base a 7+(ls.flatMap Boundary.labels).length) j :=
      ⟨⟨one,m,n,field⟩,src,stop,congrArg Sum.inl eq,by change OutputsSlice d.mem _ _; rw [mem]; exact h.labels.data⟩
    change d.regs 4 = .inl (base a 5) at dest
    change base a 5+a < _ at lo
    change base a 7+a < _ at hi
    obtain ⟨t,go,_,out,rest⟩ := Owner.table_spec input dest (by omega : base a 7+(ls.flatMap Boundary.labels).length < 2^w) small
      (by omega) rfl (.inr (by omega))
    exact ⟨t,((init.seq (half.seq add)).within.seq go),out,fun i hi => rest i (by omega)⟩
  obtain ⟨t,run,out,fr⟩ := page_spec P ready (by unfold seedArgs; decide) call
  rw [len] at run
  exact ⟨t,run.mono (by unfold ownerTime; change 8+_ ≤ _; omega),seed_page o u ⟨size,out⟩,fr⟩


theorem Tables.keepSeed {t : Machine} {a : ℕ} (h : Tables G C o u a s)
    (e : Changed a s t 5) : Tables G C o u a t := by
  obtain ⟨π,test,keys⟩ := h.pattern
  exact ⟨⟨π,e.packed test (by decide),e.packed keys (by decide)⟩,
    e.vector h.zero (by decide),⟨e.packed h.edges.graph (by decide),h.edges.addr.keep e,h.edges.size⟩,
    e.packed h.labels (by decide),(congrFun e.regs _).trans h.edgeEnd,
    (congrFun e.regs _).trans h.layerEnd,(congrFun e.regs _).trans h.stepSize,
    (congrFun e.regs _).trans h.count,(congrFun e.regs _).trans h.right⟩

end GraphAlgorithms.Congestion.Network.Balance
