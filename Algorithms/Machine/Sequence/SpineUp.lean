module
public import Algorithms.Machine.Record.Pop
public import Algorithms.Machine.Sequence.SpineMerge

/-! Pop the sibling frame and rebuild one level. The direction is
a static parameter. It determines which of the two groups goes first. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {r c : Carry α h}

def pop : Code real 40 := Record.pop 24 1 [30,31]

structure Popped (a : Layout α) (s t : State) (p : ℕ) (r : Carry α h) : Prop where
  ptr : t.regs 24 = .inl p
  other : Inputs a t r 30 31
  keep : ∀ i, i ≠ 24 → i ≠ 30 → i ≠ 31 → t.regs i = s.regs i
  mem : t.mem = s.mem

theorem pop_spec (ok : Ready w b a g s) (ht : h < b) (pos : s.regs 24 = .inl (p+2))
    (room : p+2 < 2^w) (data : FrameAt a s p r) :
    ∃ t, Exec w pop s t 4 ∧ Popped a s t p r := by
  have one : s.regs 1 = .inl 1 := ok.init.setup.one
  obtain ⟨_,f₁,f₂⟩ := group_fit ok.arena ht r
  have packed : Record.Packed s p [.inl (first a r),.inl (second a r)] :=
    ⟨data.1,data.2,trivial⟩
  obtain ⟨t,e,ptr,regs,keep,mem⟩ := Record.pop_spec [30,31] (p := p) pos one
    (by decide) (by decide) (by decide) (by decide) room rfl packed
    (by simp [Record.Valid,admissible,f₁,f₂])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at regs
  exact ⟨t,e,⟨ptr,⟨regs.1,regs.2.1⟩,fun i h₁ h₂ h₃ => keep i h₁ (by simp [h₂,h₃]),mem⟩⟩

def place : Side → Code real 40
  | .left => merge 28 29 30 31
  | .right => merge 30 31 28 29

def up (side : Side) : Code real 40 := .seq pop (place side)

variable [DecidableEq α]

theorem place_spec (side : Side) (ok : Ready w b a g s) (ht : h < b)
    (lc : Group a g s c) (rc : Group a g s r) (left : Inputs a s c 28 29)
    (right : Inputs a s r 30 31) (nd : (groupKeys (rebuild side c r)).Nodup)
    (len : (rebuild side c r).items.length < 2^b) :
    ∃ t f, ExecWithin w (place side) s t 207 ∧ CarryOut w b a g f s t (rebuild side c r) := by
  cases side <;> simp only [rebuild,ordered,combine_items,group_combine] at nd len ⊢
  · exact merge_spec ok ht lc rc left right (by decide) nd len
  · exact merge_spec ok ht rc lc right left (by decide) nd len

structure Up (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : State) (p : ℕ)
    (c : Carry α h) : Prop where
  ready : Ready w b a f t
  group : Group a f t c
  closed : Closed f c
  ptrs : Inputs a t c 28 29
  edits : Wrote a b (groupKeys c) g f s t p
  upper : ∀ j ≥ limit a b, p+2*h ≤ j → t.mem j = s.mem j
  sp : t.regs 24 = .inl p
  base : t.regs 25 = s.regs 25
  fixed : ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i

theorem up_spec (side : Side) (ok : Ready w b a g s) (ht : h < b)
    (pos : s.regs 24 = .inl (p+2)) (room : p+2 < 2^w) (data : FrameAt a s p r)
    (lc : Group a g s c) (rc : Group a g s r) (left : Inputs a s c 28 29)
    (nd : (groupKeys (rebuild side c r)).Nodup) (len : (rebuild side c r).items.length < 2^b) :
    ∃ t f, ExecWithin w (up side) s t 214 ∧ Up w b a g f s t p (rebuild side c r) := by
  obtain ⟨u,e,out⟩ := pop_spec ok ht pos room data
  have stable (i : Fin 40) (hi : i.val ≤ 20 ∨ i = 22 ∨ i = 25 ∨ i = 28 ∨ i = 29 ∨ 33 ≤ i.val) :
      u.regs i = s.regs i := out.keep i (by omega) (by omega) (by omega)
  have ready := sameRegs ok out.mem (fun i hi => stable i (by omega))
  have same : Wrote a b [] g g s u p := .same out.mem
  obtain ⟨t,f,run,res⟩ := place_spec side ready ht
    (same.group lc ht (by simp)) (same.group rc ht (by simp))
    ⟨(stable 28 (by decide)).trans left.ptr,(stable 29 (by decide)).trans left.more⟩ out.other nd len
  exact ⟨t,f,(e.within.seq run).mono (by decide),⟨res.ready,res.group,res.closed,⟨res.ptr,res.more⟩,
    (Wrote.same out.mem).trans (.ofEdits res.edits),
    fun j hj _ => (res.edits.rest j hj).trans (congrFun out.mem j),
    (res.fixed 24 (by decide) (by decide)).trans out.ptr,
    (res.fixed 25 (by decide) (by decide)).trans (stable 25 (by decide)),
    fun i hi => (res.fixed i (by omega) (.inr hi)).trans (stable i (.inr (by omega)))⟩⟩

end RAMLib.Algebraic.Spine
