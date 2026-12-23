module
public import Algorithms.Structures.Sequence.SpineJoin
public import Algorithms.Structures.Sequence.Detach

/-! Optional path fragments. Zero stands for the empty sequence.
An internal fragment has valid child links but its former parent
pointer may still be live until the next join. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {r l : Rope α} {stop : ℕ}

def rootAddr (a : Layout α) : Rope α → ℕ
  | .empty => 0
  | .full z => address a z.tree

def Held (a : Layout α) (g : Guide α) (s : State) : Rope α → Prop
  | .empty => True
  | .full z => Holds a g s z.tree

def Sized (b : ℕ) (r : Rope α) := r.keys.length < 2^b

theorem Sized.items (fit : Sized b r) : r.items.length < 2^b := by
  rwa [Sized,Rope.keys,List.length_map] at fit

theorem Sized.height {c : Chunk α} (fit : Sized b (.full c)) : c.height < b :=
  Rope.height_lt c.tree fit.items

theorem Sized.addr (fit : Sized b r) (ok : Arena w b a) : rootAddr a r < 2^w := by
  cases r with
  | empty => exact Nat.two_pow_pos _
  | full z => exact (address_fit ok fit.height z.tree).2

theorem Held.frame (ok : Held a g s r) (mem : t.mem = s.mem) : Held a g t r := by
  cases r with
  | empty => trivial
  | full z => exact Present.frame ok mem

structure Effect (a : Layout α) (b : ℕ) (xs : List α) (g f : Guide α)
    (s t : State) (p stop : ℕ) : Prop extends Wrote a b xs g f s t p where
  upper : ∀ j ≥ limit a b, stop ≤ j → t.mem j = s.mem j

theorem Effect.same (mem : t.mem = s.mem) : Effect a b xs g g s t p stop :=
  ⟨.same mem,fun j _ _ => congrFun mem j⟩

theorem Effect.ofEdits (e : Edits a b xs g f (view s) (view t)) :
    Effect a b xs g f s t p stop :=
  ⟨.ofEdits e,fun j h _ => e.rest j h⟩

theorem Effect.trans (e : Effect a b xs g f s t p stop) (d : Effect a b xs f q t u p stop) :
    Effect a b xs g q s u p stop :=
  ⟨e.toWrote.trans d.toWrote,fun j lo hi => (d.upper j lo hi).trans (e.upper j lo hi)⟩

theorem Effect.mono {p' stop' : ℕ} (e : Effect a b xs g f s t p stop) (sub : xs ⊆ ys)
    (lo : p' ≤ p) (hi : stop ≤ stop') : Effect a b ys g f s t p' stop' :=
  ⟨e.toWrote.mono sub lo,fun j hj h => e.upper j hj (hi.trans h)⟩

theorem Effect.held (e : Effect a b xs g f s t p stop) (ok : Held a g s r)
    (fit : Sized b r) (dis : r.keys.Disjoint xs) : Held a f t r := by
  cases r with
  | empty => trivial
  | full z => exact e.toWrote.keep ok fit.height dis

theorem Effect.index (e : Effect a b xs g f s t p stop) (ok : r.Indexed g)
    (dis : r.keys.Disjoint xs) : r.Indexed f :=
  ok.frame (fun n k hk => e.guide n k (dis hk))

structure Complete (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : State) (p : ℕ) (r : Rope α) :
    Prop where
  ready : Ready w b a f t
  held : Held a f t r
  index : r.Indexed f
  ptr : t.regs 15 = .inl (rootAddr a r)
  edits : Effect a b r.keys g f s t p (p+2*b)
  sp : t.regs 24 = .inl p
  base : t.regs 25 = .inl p
  fixed : ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i

theorem Complete.before (out : Complete w b a g f t u p r) (mem : t.mem = s.mem)
    (keep : ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i) : Complete w b a g f s u p r :=
  ⟨out.ready,out.held,out.index,out.ptr,(Effect.same mem).trans out.edits,out.sp,out.base,
    fun i hi => (out.fixed i hi).trans (keep i hi)⟩

end RAMLib.Algebraic.Spine
