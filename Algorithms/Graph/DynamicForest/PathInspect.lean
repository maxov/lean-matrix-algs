import Algorithms.Structures.Sequence.PathZero
import Algorithms.Graph.DynamicForest.PathDrain

/-! Detect an exhausted edge and return the endpoints for a cut. With no such edge both pointers are null. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}

theorem endpoints {m : Option (V × ℝ)} (best : Bottleneck P x f m)
    (parent : Represents P up) :
    (zeroChild up m).map Prod.fst = zeroKey m ∧
    (zeroChild up m).map Prod.snd = (zeroKey m).bind up := by
  cases m with
  | none => exact ⟨rfl,rfl⟩
  | some pair =>
    obtain ⟨v,d⟩ := pair
    have edge : ∃ y, P v y := by
      by_contra! off
      exact best.1.2 off
    obtain ⟨y,hy⟩ := edge
    by_cases hd : d = 0 <;> simp [zeroChild,zeroKey,hd,(parent _ _).mpr hy]

def inspect : Code real 45 :=
  .seq (.op (.const 40 (.rational 0))) (.seq drainPath (sub (zeroLookup 37)))

def found (idx : Index V) (e : Exposure V) :=
  zeroChild idx.up (drain e 0).before

structure Inspected (w b : ℕ) (a : Layout V) (p : ℕ) (idx : Index V) (e : Exposure V)
    (z t : Bank) : Prop where
  stored : Stored w b a p idx.up (drain e 0).store (core t)
  child : t.regs 16 = .inl (ref a ((found idx e).map Prod.fst))
  parent : t.regs 18 = .inl (ref a ((found idx e).map Prod.snd))
  keep : ∀ i : Fin 45, 41 ≤ i.val → t.regs i = z.regs i
  mem : ∀ j ≥ p+4*b, t.mem j = z.mem j

variable [Fintype V]

theorem inspect_spec (h : Rooted P) (ok : idx.Valid P D f)
    (size : Fintype.card V < 2^b) (pos : Nonnegative P f)
    (stored : Stored w b a p idx.up idx.paths (core z)) (input : z.regs 18 = .inl (a.addr 0 x)) :
    let out := idx.view b (Fintype.card V) x
    ∃ t, ExecWithin w inspect z t (sendCost b out.splices + 7) ∧ Inspected w b a p idx out z t := by
  let m := z.set 40 (.inr 0)
  have same : core m = core z := by
    have eq : (core m).regs = (core z).regs := by
      funext i
      have ne : regs i ≠ 40 := by intro eq; have : i.val = 40 := congrArg Fin.val eq; omega
      exact Function.update_of_ne ne _ _
    exact congrArg (fun r => Data.mk r z.mem) eq
  obtain ⟨u,ex,sent⟩ := drainPath_spec (x := x) (z := m) (k := 0) h ok size (same.symm ▸ stored) input rfl
  obtain ⟨v,run,live,mem,child,parent⟩ :=
    sent.stored.live.zeroLookup_run stored.space sent.stored.links sent.result.first (by decide)
  obtain ⟨t,read,eq,keep⟩ := RAMLib.Registers.invokeWithin (by decide : 40 ≤ 45) (x := u) run
  subst v
  obtain ⟨left,right⟩ := endpoints (ok.inspect h size pos x).2.1 ok.parent
  have init : Exec (M := real) w (.op (.const 40 (.rational 0))) z m 1 := RAMLib.Algebraic.exec_zero
  refine ⟨t,(init.within.seq (ex.seq read)).mono (by omega),
    ⟨⟨live,stored.space,sent.stored.links.keep stored.space (fun j _ => congrFun mem j)⟩,?_,?_,?_,?_⟩⟩
  · unfold found; rw [left]; exact child
  · unfold found; rw [right]; exact parent
  · intro i hi
    rw [keep i (by omega),sent.keep i (by omega)]
    simp [m,Data.set,show i ≠ 40 by omega]
  exact fun j hj => (congrFun mem j).trans (sent.mem j hj)

end GraphAlgorithms.DynamicForest.Machine
