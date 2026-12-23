import Algorithms.Graph.DynamicForest.Theory.Drain
import Algorithms.Structures.Sequence.PathEdges
import Algorithms.Graph.DynamicForest.PathEvent

/-! Send at most the budget in register 40 along the path from the leaf in 18. The sentinel is excluded. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}

def focusPath : Code real 45 := .seq (sub accessPath) (.op (.copy 32 40))

def drainPath : Code real 45 := .seq focusPath (sub edges)

def sendCost (b j : ℕ) := cost b j + (1 + (16 + adjustCost b))

structure Sent (w b : ℕ) (a : Layout V) (p : ℕ) (idx : Index V) (e : Exposure V)
    (k : ℝ) (z t : Bank) : Prop where
  stored : Stored w b a p idx.up (drain e k).store (core t)
  path : t.regs 39 = .inl (rootAddr a (drain e k).path)
  result : Charged a (core t) k (drain e k).before (drain e k).after
  keep : ∀ i : Fin 45, 40 ≤ i.val → t.regs i = z.regs i
  mem : ∀ j ≥ p+4*b, t.mem j = z.mem j

variable [Fintype V]

theorem focusPath_spec (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths (core z)) (input : z.regs 18 = .inl (a.addr 0 x))
    (cap : z.regs 40 = .inr k) :
    let out := idx.view b (Fintype.card V) x
    ∃ t, ExecWithin w focusPath z t (cost b out.splices + 1) ∧
      Stored w b a p idx.up out.store (core t) ∧
      t.regs 39 = .inl (rootAddr a out.path) ∧ t.regs 32 = .inr k ∧
      (∀ i : Fin 45, 40 ≤ i.val → t.regs i = z.regs i) ∧
      ∀ j ≥ p+4*b, t.mem j = z.mem j := by
  obtain ⟨v,y,accessRun,atY,_,_,_,frame⟩ :=
    accessPath_spec (x := x) h ok size stored input
  obtain ⟨u,ex,eq,keep⟩ := RAMLib.Registers.invokeWithin (by decide : 40 ≤ 45) (x := z) accessRun.within
  subst v
  let m := u.set 32 (.inr k)
  have cp := RAMLib.Algebraic.exec_realCopy (b := 32) (w := w) ((keep 40 (by decide)).trans cap)
  have live := atY.live.frame (t := core m) rfl (by
    intro i hi
    have ne : regs i ≠ 32 := by intro eq; have : i.val = 32 := congrArg Fin.val eq; omega
    exact Function.update_of_ne ne _ _)
  refine ⟨m,ex.seq cp.within,⟨live,stored.space,atY.links⟩,atY.root,rfl,?_,frame⟩
  intro i hi
  simp [m,Data.set,show i ≠ 32 by omega,keep i hi]

theorem drainPath_spec (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths (core z)) (input : z.regs 18 = .inl (a.addr 0 x))
    (cap : z.regs 40 = .inr k) :
    let out := idx.view b (Fintype.card V) x
    ∃ t, ExecWithin w drainPath z t (sendCost b out.splices) ∧ Sent w b a p idx out k z t := by
  obtain ⟨m,ex,mid,ptr,val,keep,frame⟩ := focusPath_spec h ok size stored input cap
  have spec := expose_spec h ok.pref ok.paths size ok.parent x
  have nd := spec.record.path.nodup (ok.pref.expose h x) h
  obtain ⟨d,run,live',ptr,answer,mem⟩ :=
    mid.live.edges_run (k := k) spec.record.holds nd (nd.length_le_card.trans_lt size) ptr val spec.root.choose_spec.1
  obtain ⟨t,edit,eq,keep'⟩ := RAMLib.Registers.invokeWithin (by decide : 40 ≤ 45) (x := m) run
  subst d
  refine ⟨t,(ex.seq edit).mono (by unfold sendCost; omega),
    ⟨⟨live',stored.space,mid.links.keep stored.space mem⟩,ptr,answer,?_,?_⟩⟩
  · intro i hi
    exact (keep' i hi).trans (keep i hi)
  exact fun j hj => (mem j hj).trans (frame j hj)

end GraphAlgorithms.DynamicForest.Machine
