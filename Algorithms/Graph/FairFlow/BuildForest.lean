import Algorithms.Graph.FairFlow.BuildArcs
import Algorithms.Matrix.Workspace.Gather

/-! Build the forest input and terminal vector in scratch space, leaving
the input pages intact for the boundary scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E}
    {w a : ℕ} {s t : Machine} {u v : V}

def terminals (u v : V) : Fin 2 → Fin (Fintype.card V) :=
  ![Fintype.equivFin V u,Fintype.equivFin V v]

def buildPair : Workspace.Program :=
  .seq (fill 34 37 16) <| .seq (setAt 32 38 0 16) (setAt 33 43 0 16)

structure Constants (V : Type) [Fintype V] (s : Machine) : Prop where
  count : get s 34 = .inl (Fintype.card V)
  zero : get s 37 = .inr 0
  one : get s 38 = .inr 1
  neg : get s 43 = .inr (-1)

theorem Constants.keep (h : Constants V s) (e : get t = get s) : Constants V t :=
  ⟨(congrFun e _).trans h.count,(congrFun e _).trans h.zero,
    (congrFun e _).trans h.one,(congrFun e _).trans h.neg⟩

theorem buildPair_spec [DecidableEq V] (ready : Workspace.Ready w a s)
    (c : Constants V s) (size : Fintype.card V < a) (ne : u ≠ v)
    (idx : Packed a s 0 (keys (terminals u v))) :
    ∃ t, ExecWithin w buildPair s t (23+4*Fintype.card V) ∧
      Stored a t 16 (COO.flatten (Network.pair u v 1)) ∧ Changed a s t 16 := by
  obtain ⟨m,clear,empty,e⟩ := fill_spec ready c.count c.zero size 16
  obtain ⟨d,left,unit,f⟩ := setAt_spec (k := 0) (e.ready ready)
    (e.packed idx (by decide)) empty (e.ready ready).zero (c.keep e.regs).one
  have g := e.trans f
  obtain ⟨t,right,res,r⟩ := setAt_spec (k := 1) (g.ready ready)
    (g.packed idx (by decide)) unit (g.ready ready).one (c.keep g.regs).neg
  refine ⟨_,(clear.seq (left.seq right)).mono (by omega),?_,g.trans r⟩
  convert res using 1
  funext i
  obtain ⟨x,rfl⟩ := (Fintype.equivFin V).surjective i
  by_cases he : x = v
  · subst x; simp [terminals,COO.flatten,Network.pair,ne]
  simp [terminals,COO.flatten,Network.pair,Function.update_apply,Ne.symm he,eq_comm]

open ForestScan

def buildForest : Workspace.Program :=
  .seq buildRoots <| .seq buildArcs buildPair

theorem buildForest_spec [DecidableEq V] (ready : Workspace.Ready w a s) (c : Constants V s)
    (room : Room G w a) (h : EdgeData G a s)
    (idx : Packed a s 0 (keys (terminals u v))) (ne : u ≠ v) :
    ∃ t, ExecWithin w buildForest s t G.forestTime ∧
      Raw G a t.mem ∧ Stored a t 16 (COO.flatten (Network.pair u v 1)) ∧ Before a s t 9 := by
  obtain ⟨m,init,heads,ptrs,values,e⟩ := buildRoots_spec ready room.vertices c.count c.zero
  have cm := c.keep e.regs
  have ed : EdgeData G a m := ⟨e.packed h.graph (by decide),
    ⟨(congrFun e.regs _).trans h.addr.count,(congrFun e.regs _).trans h.addr.row,
      (congrFun e.regs _).trans h.addr.col,(congrFun e.regs _).trans h.addr.value⟩,h.size⟩
  obtain ⟨d,scan,data,regs,fr⟩ := buildArcs_spec (e.ready ready) room ed cm.one cm.neg
  have bound := room.edges
  have n := room.vertices
  have f : Before a m d 14 := ⟨regs,fun _ lt => fr _ (.inl lt),
    fun j ge => fr _ (.inr (by change 64+14*a+_ ≤ j; omega))⟩
  have g := e.trans (f.shrink (by decide))
  obtain ⟨t,make,out,r⟩ := buildPair_spec (g.ready ready) (c.keep g.regs)
    h.size ne (g.packed idx (by decide))
  refine ⟨t,(init.seq (scan.seq make)).mono (by unfold forestTime; omega),?_,out,g.thenWrite r (by decide)⟩
  apply Raw.keep (mem := d.mem) _ (fun _ _ hi => r.mem _ (.inl hi))
  refine ⟨n,bound,?_,Record.keepSlice ptrs ?_,Record.keepSlice values ?_,data⟩
  · intro x
    have : Indexed.Transfers.loc x < Fintype.card V := (Fintype.equivFin V x).isLt
    exact (f.mem _ (by change 64+9*a+Indexed.Transfers.loc x < 64+14*a; omega)).trans (heads x)
  · intro j _ hi
    rw [(sizes V a).1] at hi
    exact f.mem _ (by change j < 64+10*a+_ at hi; change j < 64+14*a; omega)
  intro j _ hi
  rw [(sizes V a).2] at hi
  exact f.mem _ (by change j < 64+11*a+_ at hi; change j < 64+14*a; omega)

end GraphAlgorithms.Congestion.Network.Balance
