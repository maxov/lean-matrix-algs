import Algorithms.Structures.Traversal.Stack
import Algorithms.Graph.DynamicForest.Theory.Clean
import Algorithms.Graph.DynamicForest.PathStream
import Algorithms.Graph.DynamicForest.PathInspect

/-! A stack of roots of pending searches. The cut list grows separately, in discovery order. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest.Machine
open Classical RAMLib.Sequence RAMLib.Algebraic.PathNode RAMLib.Algebraic.PathLookup
open RAMLib.Algebraic.Spine RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {a : Layout V} {s t : RAMLib.Algebraic.Spine.State} {P D : V → V → Prop}
    {w b p n : ℕ} {f : V → ℝ} {v x : V} {A : Shelf V} {r : Rope V} {up : V → Option V}
variable {idx : Index V} {z z' : Bank} {k : ℝ} {e : Exposure V}
open RAMLib.Algebraic (belowLength wordLt_eval)
variable {base o : ℕ} {xs : List V} {u y : V}

def leaf (a : Layout V) (x : V) : ℕ ⊕ ℝ := .inl (a.addr 0 x)

structure Work (w b : ℕ) (a : Layout V) (p base o : ℕ) (idx : Index V) (z : Bank)
    (xs : List V) : Prop where
  stored : Stored w b a p idx.up idx.paths (core z)
  stack : RAMLib.Algebraic.Stack.Holds (leaf a) z 43 base xs
  start : z.regs 42 = .inl base
  out : z.regs 44 = .inl o
  sep : endLinks a p ≤ base

theorem Work.frame (h : Work w b a p base o idx z xs) {idx' : Index V}
    (st : Stored w b a p idx'.up idx'.paths (core z'))
    (regs : ∀ i : Fin 45, 42 ≤ i.val → z'.regs i = z.regs i)
    (mem : ∀ j ≥ endLinks a p, z'.mem j = z.mem j) :
    Work w b a p base o idx' z' xs :=
  ⟨st,h.stack.keep (regs 43 (by decide)) (fun j lo _ => mem j (h.sep.trans lo)),
    (regs 42 (by decide)).trans h.start,(regs 44 (by decide)).trans h.out,h.sep⟩

theorem Work.discard (h : Work w b a p base o idx z (x::xs))
    (fit : base+xs.length+1 < 2^w) :
    ∃ t, Exec (M := real) w (.op (.alu .wordSub 43 ![43,1])) z t 1 ∧
      Work w b a p base o idx t xs ∧ t.mem = z.mem := by
  obtain ⟨t,e,stack,fr⟩ := h.stack.drop h.stored.one fit
  exact ⟨t,e,⟨h.stored.external (fun j _ => fr.mem j (by simp))
    (fun i hi => fr.reg i (by simp; omega)),stack,(fr.reg 42 (by decide)).trans h.start,
    (fr.reg 44 (by decide)).trans h.out,h.sep⟩,fr.mem_eq⟩

theorem Stored.zero (h : Stored w b a p up A (core z)) : z.regs 0 = .inl 0 := by
  obtain ⟨_,ok,_⟩ := h.live.valid
  exact ok.init.setup.zero

def search : Code real 45 := .seq (RAMLib.Algebraic.Stack.peek 43 1 18) inspect

variable [Fintype V]

theorem Work.search (h : Work w b a p base o idx z (x::xs))
    (root : Rooted P) (ok : idx.Valid P D f) (size : Fintype.card V < 2^b)
    (pos : Nonnegative P f) (fit : base+xs.length+1 < 2^w) :
    let e := idx.view b (Fintype.card V) x
    ∃ t, ExecWithin w Machine.search z t (sendCost b e.splices + 9) ∧
      Work w b a p base o (idx.drained e 0) t (x::xs) ∧
      t.regs 16 = .inl (ref a ((found idx e).map Prod.fst)) ∧
      t.regs 18 = .inl (ref a ((found idx e).map Prod.snd)) ∧
      ∀ j ≥ endLinks a p, t.mem j = z.mem j := by
  have bound : a.addr 0 x < 2^w := h.stored.space.bound (some x)
  obtain ⟨m,e,key,_,fr⟩ := h.stack.peek (i := 18) h.stored.one (by decide) fit
    (by simp [leaf,admissible,bound])
  have st := h.stored.external (u := m) (fun j _ => fr.mem j (by simp))
    (fun i hi => fr.reg i (by simp; omega))
  obtain ⟨t,ex,out⟩ := inspect_spec (x := x) root ok size pos st key
  have mem (j) (hj : endLinks a p ≤ j) : t.mem j = z.mem j := by
    have := h.stored.space.sep x
    have := link_below a p x
    exact (out.mem j (by omega)).trans (fr.mem j (by simp))
  refine ⟨t,(e.within.seq ex).mono (by omega),h.frame out.stored ?_ mem,out.child,out.parent,mem⟩
  exact fun i hi => (out.keep i (by omega)).trans (fr.reg i (by simp; omega))

end GraphAlgorithms.DynamicForest.Machine
