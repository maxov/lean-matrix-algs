module
public import Algorithms.Structures.Sequence.SpineTrace

/-! Execute both loops and return one indexed root. A final pair
is combined into a new root exactly when the last level overflows. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

def traverse (side : Side) : Code real 40 :=
  Unwind.code (belowLength 0 26) (belowLength 25 24) (down side) (base side) (up side)

def close : Code real 40 :=
  .branch (belowLength 0 29) (makeTwo 28 29) (.op (.copy 15 28))

def travel (side : Side) : Code real 40 := .seq (traverse side) close

structure Joined (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : State) (p : ℕ)
    (z : Chunk α) : Prop where
  ready : Ready w b a f t
  tree : Holds a f t z.tree
  root : f z.height z.tree.key = none
  ptr : t.regs 15 = .inl (address a z.tree)
  edits : Wrote a b z.tree.keys g f s t p
  upper : ∀ j ≥ limit a b, p+2*b ≤ j → t.mem j = s.mem j
  sp : t.regs 24 = .inl p
  base : t.regs 25 = s.regs 25
  fixed : ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i

variable [DecidableEq α]

theorem close_spec {c : Carry α h} (out : Up w b a g f s t p c)
    (ht : h < b) (nd : (groupKeys c).Nodup) (len : (groupKeys c).length < 2^b) :
    ∃ u q, ExecWithin w close t u 102 ∧ Joined w b a g q s u p c.finish := by
  cases c with
  | one x =>
    let u := t.set 15 (.inl (address a x))
    have run : Exec w (.op (.copy 15 28)) t u 1 :=
      exec_copy out.ptrs.ptr (address_fit out.ready.arena ht x).2
    refine ⟨u,f,⟨3,by decide,.branch_neg (single_test out.ready out.ptrs) run⟩,
      ⟨startCall out.ready 15 (by decide) (by decide) _,
        Present.frame out.group rfl,out.closed,rfl,out.edits.trans (.same rfl),
        fun j hj hi => out.upper j hj (by omega),out.sp,out.base,?_⟩⟩
    intro i hi
    simp [u,Data.set,show i ≠ 15 by omega,out.fixed i hi]
  | pair x y =>
    have yes := double_test out.ready ht out.ptrs
    rw [group_pair] at nd
    rw [groupKeys,List.length_map,Carry.items] at len
    obtain ⟨u,q,run,r,keep⟩ := makeTwo_spec out.ready ht out.ptrs.ptr out.ptrs.more (by decide)
      out.group.1 out.group.2 nd len
    have edits := out.edits
    rw [group_pair,← Guide.keys_two] at edits
    exact ⟨u,q,⟨102,le_rfl,.branch_pos yes run⟩,
      ⟨r.bank,r.present,r.root,r.ptr,edits.trans (.ofEdits r.edits),
        fun j hj hi => (r.edits.rest j hj).trans (out.upper j hj (by omega)),
        (keep 24 (by decide)).trans out.sp,(keep 25 (by decide)).trans out.base,
        fun i hi => (keep i (by omega)).trans (out.fixed i hi)⟩⟩

theorem travel_spec (side : Side) {d k : ℕ} {small : Tree α k} {large : Tree α (k+d)}
    (ok : Ready w b a g s) (one : Holds a g s small) (two : Holds a g s large)
    (nd : (groupKeys (descend side small d large)).Nodup)
    (len : (groupKeys (descend side small d large)).length < 2^b)
    (xp : s.regs 27 = .inl (address a small)) (yp : s.regs 15 = .inl (address a large))
    (sp : s.regs 24 = .inl p) (bottom : s.regs 25 = .inl p) (depth : s.regs 26 = .inl d)
    (low : limit a b ≤ p) (room : p+2*d < 2^w) :
    ∃ t f, ExecWithin w (travel side) s t (275*d+108) ∧
      Joined w b a g f s t p (descend side small d large).finish := by
  obtain ⟨v,f,run,out⟩ := trace side ok one two nd len xp yp sp bottom depth low le_rfl room
  have fit : p < 2^w := by omega
  have no := wordLt_eval fit fit (out.base.trans bottom) out.sp
  have e : ExecWithin w (traverse side) s v (275*d+4+2) := run.execute (no.trans (by simp))
  have sz := ((split_descend side small d large).parts nd).2.2.2.2.2
  rw [Tree.keys,Tree.keys,List.length_map,List.length_map] at sz
  have ht := Rope.height_lt large (by omega : large.items.length < 2^b)
  obtain ⟨t,q,finish,done⟩ := close_spec out ht nd len
  exact ⟨t,q,(e.seq finish).mono (by omega),done⟩

end RAMLib.Algebraic.Spine
