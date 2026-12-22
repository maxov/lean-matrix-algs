import Algorithms.Graph.FairFlow.BuildRoots
import Algorithms.Graph.FairFlow.BuildEdges

/-! Produce two adjacent link records per edge using the same row and column pointers as the boundary scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance.ForestScan
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Sequence
open Indexed.Transfers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {a w : ℕ} {s t : Machine}

open RAMLib.Registers
def arcPair (G : Network V E) (a : ℕ) (i : Fin (Fintype.card E)) :=
  let entry := LinkTable.entry G.parent (dir a) (node a) (fields G)
  let e := (Fintype.equivFin E).symm i
  entry (e,false) ++ entry (e,true)

theorem arcs_eq (G : Network V E) (a : ℕ) :
    arcs G a = (List.finRange _).flatMap (arcPair G a) := by
  rw [arcs,LinkTable.stream,pairedOrder,List.reverse_reverse,List.ofFn_eq_map]
  simp only [SProd.sprod,List.product,List.flatMap_map,List.flatMap_assoc]
  rfl

def arcRegs : List Reg := [15,17,1,8,9,19,13,16,18,1,9,8,19,14]

def readPair : Block :=
  .seq (loadAt 8 7 5 3) <| .seq (loadAt 9 7 6 3) <|
  .seq (.op (.alu .wordAdd 15 ![10,9])) <| .seq (.op (.alu .wordAdd 16 ![10,8])) <|
  .seq (.op (.copy 17 11)) <| .seq (.op (.alu .wordAdd 18 ![11,12])) <|
  .seq (.op (.alu .wordAdd 11 ![18,12])) <| .seq (.op (.copy 19 3))
    (.op (.alu .wordAdd 3 ![3,1]))

def buildArcs : Workspace.Program :=
  invokeWith [(1,33),(2,35),(3,32),(4,slot 14),(5,56),(6,58),(10,slot 9),(11,slot 12),(13,38),(14,43)]
    (.seq (.op (.const 12 (.word 6))) (Record.tabulate 3 2 4 1 arcRegs readPair))

structure Reading (G : Network V E) (a k : ℕ) (d : D) : Prop where
  index : d.regs 3 = .inl k
  one : d.regs 1 = .inl 1
  count : d.regs 2 = .inl (Fintype.card E)
  src : d.regs 5 = .inl (base a 2+1)
  dst : d.regs 6 = .inl (base a 2+COO.columns (Fintype.card E))
  directory : d.regs 10 = .inl (base a 9)
  cursor : d.regs 11 = .inl (base a 12+k*12)
  step : d.regs 12 = .inl 6
  pos : d.regs 13 = .inr 1
  neg : d.regs 14 = .inr (-1)
  graph : OutputsSlice d.mem (base a 2) G.indexed.cells

theorem readPair_spec (room : Room G w a) (k : Fin (Fintype.card E)) (d : D)
    (h : Reading G a k.val d) :
    ∃ u, ExecWithin w readPair d u 11 ∧ Reading G a (k.val+1) u ∧ u.regs 4 = d.regs 4 ∧
      u.mem = d.mem ∧ arcRegs.map u.regs = arcPair G a k := by
  obtain ⟨n,m,fit⟩ := room
  let x := (G.indexed.src k).val
  let y := (G.indexed.dst k).val
  have hx : x < Fintype.card V := (G.indexed.src k).isLt
  have hy : y < Fintype.card V := (G.indexed.dst k).isLt
  have data := (COO.unpack_arrays (A := G.indexed.coords) (s := d) h.graph).2
  have row := exec_loadWordAt (dst := 8) (tmp := 7) (j := x) (w := w) h.src h.index
    (by change 64+2*a+1+k.val < _; omega) (by omega) (data.row k)
  let d₁ := (d.set 7 (.inl (base a 2+1+k.val))).set 8 (.inl x)
  let b := base a 2+COO.columns (Fintype.card E)
  have col := exec_loadWordAt (s := d₁) (dst := 9) (tmp := 7) (base := 6) (index := 3)
    (a := b) (i := k.val) (j := y) (w := w) h.dst h.index
    (by change 64+2*a+(Fintype.card E+1+1)+k.val < _; omega) (by omega) (data.col k)
  let d₂ := (d₁.set 7 (.inl (b+k.val))).set 9 (.inl y)
  have dst := exec_wordAdd (x := d₂) (w := w) (dst := 15) (a := 10) (b := 9)
    (u := base a 9) (v := y) h.directory rfl (by change 64+9*a+y < _; omega)
  let d₃ := d₂.set 15 (.inl (base a 9+y))
  have src := exec_wordAdd (x := d₃) (w := w) (dst := 16) (a := 10) (b := 8)
    (u := base a 9) (v := x) h.directory rfl (by change 64+9*a+x < _; omega)
  let d₄ := d₃.set 16 (.inl (base a 9+x))
  let p := base a 12+k.val*12
  have bound : p+12 < 2^w := by change 64+12*a+k.val*12+12 < _; omega
  have first := exec_copy (s := d₄) (w := w) (dst := 17) (a := 11) (n := p) h.cursor (by omega)
  let d₅ := d₄.set 17 (.inl p)
  have second := exec_wordAdd (x := d₅) (w := w) (dst := 18) (a := 11) (b := 12)
    (u := p) (v := 6) h.cursor h.step (by omega)
  let d₆ := d₅.set 18 (.inl (p+6))
  have advance := exec_wordAdd (x := d₆) (w := w) (dst := 11) (a := 18) (b := 12)
    (u := p+6) (v := 6) rfl h.step (by omega)
  let d₇ := d₆.set 11 (.inl (p+6+6))
  have idx := exec_copy (s := d₇) (w := w) (dst := 19) (a := 3) (n := k.val) h.index (by omega)
  let d₈ := d₇.set 19 (.inl k.val)
  have inc := exec_wordAdd (x := d₈) (w := w) (dst := 3) (a := 3) (b := 1)
    (u := k.val) (v := 1) h.index h.one (by omega)
  refine ⟨d₈.set 3 (.inl (k.val+1)),
    (row.seq (col.seq (dst.seq (src.seq (first.seq (second.seq
      (advance.seq (idx.seq inc)))))))).within,
    ⟨rfl,h.one,h.count,h.src,h.dst,h.directory,?_,h.step,h.pos,h.neg,h.graph⟩,rfl,rfl,?_⟩
  · rw [Nat.succ_mul,← Nat.add_assoc]; rfl
  change [.inl (base a 9+y),.inl p,d.regs 1,.inl x,.inl y,.inl k.val,d.regs 13,
    .inl (base a 9+x),.inl (p+6),d.regs 1,.inl y,.inl x,.inl k.val,d.regs 14] = _
  simp [arcPair,LinkTable.entry,dir,node,fields,payload,pairedIndex,loc,Network.parent,
    Network.child,h.one,h.pos,h.neg,x,y,indexed,indexedBy,p,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem buildArcs_spec (ready : Workspace.Ready w a s) (room : Room G w a)
    (h : EdgeData G a s) (pos : get s 38 = .inr 1) (neg : get s 43 = .inr (-1)) :
    ∃ t, ExecWithin w buildArcs s t (10+(1+(Fintype.card E*41+2))) ∧
      OutputsSlice t.mem (base a 14) (arcs G a) ∧ get t = get s ∧
      UnchangedOutside s t (base a 14) (14*Fintype.card E) := by
  apply block_spec (i := 14) (fun m => OutputsSlice m (base a 14) (arcs G a))
    ready (by simp only [List.map_cons,List.map_nil]; decide)
  intro d mem setup
  have m := room.edges
  have fit := ready.fit
  simp only [List.map_cons,List.map_nil,List.cons.injEq,ready.one,ready.zero,ready.ptr,
    h.addr.count,h.addr.row,h.addr.col,pos,neg] at setup
  obtain ⟨one,count,idx,dest,src,dst,dir,ptr,p,n,_⟩ := setup
  have init := exec_word (s := d) (dst := 12) (by omega : 6 < 2^w)
  have start : Reading G a 0 (d.set 12 (.inl 6)) :=
    ⟨idx,one,count,src,dst,dir,by rw [Nat.zero_mul,Nat.add_zero]; exact ptr,rfl,p,n,by
      change OutputsSlice d.mem _ _
      rw [mem]; exact h.graph.data⟩
  have valid (i : Fin (Fintype.card E)) : Record.Valid w (arcPair G a i) := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc <;> exact room.space.entry G.parent _ c hc
  have stable (k : ℕ) (u v : D) (ok : Reading G a k u)
      (reg : ∀ j, j ≠ 4 → v.regs j = u.regs j)
      (rest : ∀ j, j < base a 14 ∨ base a 14+Fintype.card E*arcRegs.length ≤ j →
        v.mem j = u.mem j) : Reading G a k v := by
    refine ⟨(reg _ (by decide)).trans ok.index,(reg _ (by decide)).trans ok.one,
      (reg _ (by decide)).trans ok.count,(reg _ (by decide)).trans ok.src,
      (reg _ (by decide)).trans ok.dst,(reg _ (by decide)).trans ok.directory,
      (reg _ (by decide)).trans ok.cursor,(reg _ (by decide)).trans ok.step,
      (reg _ (by decide)).trans ok.pos,(reg _ (by decide)).trans ok.neg,
      Record.keepSlice ok.graph ?_⟩
    intro j _ hi
    have := h.graph.size
    have sep := apart a (by decide : (2 : Page) < 14)
    exact rest j (.inl (by omega))
  obtain ⟨u,run,_,out,fr⟩ := Record.tabulate_spec (body := readPair)
    (idx := 3) (len := 2) (is := arcRegs) (one := 1) (ptr := 4) (p := base a 14)
    (arcPair G a) (fun _ => rfl) valid (by decide) (by decide) (by omega)
    (by change 64+14*a+Fintype.card E*14 < _; omega) (Reading G a)
    (fun _ _ ok => ⟨ok.index,ok.count,ok.one⟩) start dest stable (readPair_spec room)
  rw [← arcs_eq] at out
  exact ⟨_,init.within.seq run,out,fun j hj => fr j (by change _ ∨ _+_*14 ≤ _; omega)⟩

end GraphAlgorithms.Congestion.Network.Balance.ForestScan
