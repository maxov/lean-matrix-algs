import Algorithms.Graph.DynamicForest.Theory.Assign
import Algorithms.Structures.Sequence.PathReplace
import Algorithms.Graph.DynamicForest.PathDrain

/-! Expose a root, install the outgoing weight at its isolated leaf and prepare the link request. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}

def assignWeight : Code real 45 :=
  .seq focusPath <| .seq (sub RAMLib.Algebraic.PathStore.replace) <|
  .seq (.op (.copy 40 39)) (.op (.copy 18 41))

def linkWeighted : Code real 45 := .seq assignWeight event

variable [Fintype V] {Q : V → V → Prop}

theorem assignWeight_spec (h : Rooted P) (ok : idx.Valid P D f) (rt : IsRoot P x)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths (core z)) (input : z.regs 18 = .inl (a.addr 0 x))
    (val : z.regs 40 = .inr k) (parent : z.regs 41 = .inl (a.addr 0 v)) :
    let out := assign idx b (Fintype.card V) x k
    ∃ t, ExecWithin w assignWeight z t (cost b out.2 + 28) ∧
      Stored w b a p out.1.up out.1.paths (core t) ∧ Request a (.link x v) t ∧
      (∀ i : Fin 45, 42 ≤ i.val → t.regs i = z.regs i) ∧
      ∀ j ≥ p+4*b, t.mem j = z.mem j := by
  obtain ⟨m,ex,mid,ptr,cap,keep,frame⟩ := focusPath_spec h ok size stored input val
  have spec := expose_spec h ok.pref ok.paths size ok.parent x
  have single := spec.singleton h ok.pref rt
  have holds := spec.record.holds
  rw [single] at holds
  unfold Index.view at ptr
  rw [single] at ptr
  have one : 1 < 2^b := by have := Fintype.card_pos_iff.mpr (Nonempty.intro x); omega
  obtain ⟨d,e,live,same,mem⟩ := mid.live.replace_run holds one ptr cap
  obtain ⟨u,run,eq,rest⟩ := RAMLib.Registers.invoke (by decide : 40 ≤ 45) (x := m) e
  subst d
  have child : u.regs 39 = .inl (a.addr 0 x) := same.trans ptr
  have par := (rest 41 (by decide)).trans ((keep 41 (by decide)).trans parent)
  let t := (u.set 40 (.inl (a.addr 0 x))).set 18 (.inl (a.addr 0 v))
  have cp := RAMLib.Algebraic.exec_copy (dst := 40) child
    (show a.addr 0 x < 2^w from stored.space.bound (some x))
  have mv := RAMLib.Algebraic.exec_copy (dst := 18) (a := 41)
    (s := u.set 40 (.inl (a.addr 0 x))) (n := a.addr 0 v) (by exact par)
    (show a.addr 0 v < 2^w from stored.space.bound (some v))
  have ready := live.frame (t := core t) rfl (by
    intro i hi
    have ne : regs i ≠ 18 := by intro eq; have : i.val = 18 := congrArg Fin.val eq; omega
    have ne' : regs i ≠ 40 := by intro eq; have : i.val = 40 := congrArg Fin.val eq; omega
    exact (Function.update_of_ne ne _ _).trans (Function.update_of_ne ne' _ _))
  refine ⟨t,(ex.seq (run.within.seq (cp.seq mv).within)).mono (by simp only [assign]; omega),
    ⟨ready,stored.space,mid.links.keep stored.space mem⟩,⟨rfl,rfl,par⟩,?_,
    fun j hj => (mem j hj).trans (frame j hj)⟩
  intro i hi
  simp [t,Data.set,show i ≠ 18 by omega,show i ≠ 40 by omega,rest i (by omega),keep i (by omega)]

theorem linkWeighted_spec (edge : Splice P Q x v) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b)
    (stored : Stored w b a p idx.up idx.paths (core z)) (input : z.regs 18 = .inl (a.addr 0 x))
    (val : z.regs 40 = .inr k) (parent : z.regs 41 = .inl (a.addr 0 v)) :
    let out := weightedLink idx b (Fintype.card V) x v k
    ∃ t, ExecWithin w linkWeighted z t (cost b out.2 + 35) ∧
      Stored w b a p out.1.up out.1.paths (core t) ∧
      (∀ i : Fin 45, 42 ≤ i.val → t.regs i = z.regs i) ∧
      ∀ j ≥ endLinks a p, t.mem j = z.mem j := by
  obtain ⟨m,e,st,req,keep,mem⟩ := assignWeight_spec edge.before ok edge.root size stored input val parent
  obtain ⟨ready,_⟩ := ok.assign edge.before edge.root size k
  obtain ⟨t,run,out⟩ := event_spec edge.before ready size st req
  refine ⟨t,(e.seq run).mono ?_,out.stored,
    fun i hi => (out.keep i hi).trans (keep i hi),?_⟩
  · simp only [weightedLink,Index.change,Index.view,cost,Nat.mul_add]
    omega
  intro j hj
  have := stored.space.sep x
  have := link_below a p x
  exact (out.mem j hj).trans (mem j (by omega))

end GraphAlgorithms.DynamicForest.Machine
