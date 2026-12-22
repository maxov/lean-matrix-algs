import Algorithms.Graph.FairFlow.EmitBucket

/-! Read one selected global vertex, find its local index and
follow the head of its adjacency list. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {order : Fin m ≃ E} {v : V} {j : ℕ}
local notation "pool" => Incidences.limit a N m

structure EdgeInput (G : Network V E) (order : Fin m ≃ E) (U : Finset V) (a q : ℕ) (s : D) : Prop
    extends Mapping U q s where
  nil : s.regs 0 = .inl 0
  two : s.regs 6 = .inl 2
  dir : s.regs 9 = .inl a
  nodes : s.regs 16 = .inl (a+Fintype.card V)
  stored : Incidences.Stored G order a s

def openRow : Block :=
  .seq (Algebraic.Record.read 3 1 [20]) <| .seq (loadAt 2 22 5 20) (loadAt 10 22 9 20)

def emitRow : Block := .seq openRow emitBucket

theorem EdgeInput.emit (h : EdgeInput G order U a q s) (hv : v ∈ U)
    (cur : s.regs 3 = .inl j) (ptr : s.regs 4 = .inl p)
    (wide : 2 < 2^w) (space : pool ≤ q) (low : q+N ≤ p) (sep : j+1 ≤ p)
    (room : p+(rowRecords G order U v).length < 2^w)
    (cell : OutputsSlice s.mem j (Stable.cell enumV v)) :
    let xs := rowRecords G order U v
    ∃ t, ExecWithin w emitRow s t ((Incidences.lists G order v).length*22+8) ∧
      EdgeInput G order U a q t ∧ t.regs 3 = .inl (j+1) ∧
      t.regs 4 = .inl (p+xs.length) ∧ OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  have sp := Incidences.space enumV order (a := a) (by omega : pool < 2^w)
  have bound := ((localIndex_lt hv).trans_le (card_le_univ _)).trans (by omega : N < 2^w)
  obtain ⟨u,read,next,vals,keep,mem⟩ := Algebraic.Record.read_spec (w := w) [20] cur h.one
    (by decide) (by decide) (by decide) (by decide) (by simp; omega)
    (vs := Stable.cell enumV v) rfl ⟨(outputsSlice_cons.mp cell).1,trivial⟩
    (by simp [Stable.cell,Algebraic.Record.Valid,admissible]; omega)
  have tag : u.regs 20 = .inl (enumV v).val := (List.cons.inj vals).1
  have label := exec_loadWordAt (tmp := 22) (dst := 2)
    ((keep 5 (by decide) (by decide)).trans h.base) tag (by omega) bound
    (by rw [mem,h.keys,lookupKey,ite_eq_left hv])
  let d := (u.set 22 (.inl (q+(enumV v).val))).set 2 (.inl (localIndex U v))
  have first := exec_loadWordAt (s := d) (base := 9) (index := 20) (tmp := 22) (dst := 10)
    (a := a) (i := (enumV v).val) ((keep 9 (by decide) (by decide)).trans h.dir) tag
    ((sp.rows v).2.trans sp.fit) (sp.bound (Incidences.lists G order v).head?)
    ((congrFun mem _).trans (h.stored.heads v))
  let z := (d.set 22 (.inl (a+(enumV v).val))).set 10
    (.inl (BucketTable.addressOf (Incidences.slot order a N) (Incidences.lists G order v).head?))
  have start : Exec w openRow s z 6 := read.seq (label.seq first)
  have reg := Frame.saved start.within
  have row : EdgeRow U a q v z :=
    ⟨h.toMapping.keep (Frame.savedList start.within _ rfl) (fun _ _ _ => congrFun mem _),
      (reg 0 rfl).trans h.nil,(reg 6 rfl).trans h.two,(reg 16 rfl).trans h.nodes,rfl⟩
  obtain ⟨t,run,last,out,fr⟩ := row.emit hv (BucketTable.Holds.keep h.stored sp
    (fun _ _ _ => congrFun mem _)) rfl ((reg 4 rfl).trans ptr) wide space low room
  have go : ExecWithin w emitRow s t ((Incidences.lists G order v).length*22+8) :=
    (start.within.seq run).mono (by omega)
  have fixed := Frame.saved go
  have rest : Outside s t p (rowRecords G order U v).length :=
    fun i hi => (fr i hi).trans (congrFun mem i)
  exact ⟨t,go,⟨h.toMapping.keep (Frame.savedList go _ rfl) (fun i _ hi => rest i (by omega)),
    (fixed 0 rfl).trans h.nil,(fixed 6 rfl).trans h.two,(fixed 9 rfl).trans h.dir,
    (fixed 16 rfl).trans h.nodes,BucketTable.Holds.keep h.stored sp
      (fun i _ hi => rest i (by omega))⟩,(Frame.saved run 3 rfl).trans next,last,out,rest⟩

end GraphAlgorithms.Congestion.Network.Regional
