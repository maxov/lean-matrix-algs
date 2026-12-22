import Algorithms.Machine.RAM.Prefix
import Algorithms.Machine.Sequence.PathEdit
import Algorithms.Graph.DynamicForest.PathExpose

/-! Keep the optional link edit in two extra registers while exposing the parent endpoint. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open RAMLib.Registers
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {e : Event V} {es : List (Event V)}

def src : Event V → Option V
  | .expose _ => none
  | .link x _ | .cut x _ => some x

def dst : Event V → Option V
  | .link _ y => some y
  | _ => none

theorem event_update (e : Event V) (up : V → Option V) :
    update up (src e) (dst e) = e.update up := by cases e <;> rfl

abbrev Bank := Data real 45
abbrev regs := initial (by decide : 40 ≤ 45)
abbrev core (z : Bank) := RAMLib.Registers.view regs z
abbrev sub (c : Code real 40) := rename regs c

def event : Code real 45 :=
  .seq (sub accessPath) <| .seq (.op (.copy 3 40)) <|
  .seq (.op (.copy 4 41)) (sub setLink)

structure Request (a : Layout V) (e : Event V) (z : Bank) : Prop where
  focus : z.regs 18 = .inl (a.addr 0 e.focus)
  source : z.regs 40 = .inl (ref a (src e))
  target : z.regs 41 = .inl (ref a (dst e))

structure Complete (w b : ℕ) (a : Layout V) (p : ℕ) (idx : Index V)
    (e : Event V) (z z' : Bank) (out : Exposure V) : Prop where
  stored : Stored w b a p (e.update idx.up) out.store (core z')
  answer : z'.regs 16 = .inl (ref a out.path.last?)
  keep : ∀ i : Fin 45, 42 ≤ i.val → z'.regs i = z.regs i
  mem : ∀ j ≥ endLinks a p, z'.mem j = z.mem j

variable [Fintype V]

theorem event_spec {z : Bank} (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths (core z)) (req : Request a e z) :
    let out := expose idx.up b (Fintype.card V) idx.paths e.focus
    ∃ t, ExecWithin w event z t (cost b out.splices+5) ∧ Complete w b a p idx e z t out := by
  obtain ⟨v,y,accessRun,atY,_,_,_,frame⟩ :=
    accessPath_spec (x := e.focus) h ok size stored req.focus
  obtain ⟨u,ex,eq,keep⟩ := invokeWithin (by decide : 40 ≤ 45) (x := z) accessRun.within
  subst v
  let m := (u.set 3 (.inl (ref a (src e)))).set 4 (.inl (ref a (dst e)))
  have same (i : Fin 45) (hi : i ≠ 3) (hj : i ≠ 4) : m.regs i = u.regs i := by
    simp [m,Data.set,hi,hj]
  have moved := RAMLib.Algebraic.exec_copy (dst := 3) ((keep 40 (by decide)).trans req.source)
    (stored.space.bound (src e))
  have cp := RAMLib.Algebraic.exec_copy (s := u.set 3 (.inl (ref a (src e)))) (dst := 4) (a := 41)
    (n := ref a (dst e)) (by exact (keep 41 (by decide)).trans req.target)
    (stored.space.bound (dst e))
  have ready := atY.live.frame (t := core m) rfl (by
    intro i hi
    exact same (regs i) (by intro eq; have : i.val = 3 := congrArg Fin.val eq; omega)
      (by intro eq; have : i.val = 4 := congrArg Fin.val eq; omega))
  obtain ⟨d,run,live,links,ans,_,mem⟩ := setLink_spec (src := src e) (dst := dst e)
    (next := idx.up) ready stored.space atY.links rfl rfl
  obtain ⟨t,edit,eq,keep'⟩ := invokeWithin (by decide : 40 ≤ 45) (x := m) run
  subst d
  rw [event_update] at links
  refine ⟨t,ex.seq (moved.within.seq (cp.within.seq edit)),⟨⟨live,stored.space,links⟩,?_,?_,?_⟩⟩
  · rw [atY.last]
    exact ans.trans atY.key
  · intro i hi
    exact (keep' i (by omega)).trans ((same i (by omega) (by omega)).trans (keep i (by omega)))
  intro j hj
  have sep := stored.space.sep y
  have lim := link_below a p y
  exact (mem j hj).trans (frame j (by omega))

end GraphAlgorithms.DynamicForest.Machine
