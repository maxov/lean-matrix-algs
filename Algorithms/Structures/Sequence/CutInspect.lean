module
public import Algorithms.Structures.Sequence.CutChoose

/-! Read the two prefix counts after propagating the root tag.
For both branch sizes the same instructions prepare the comparison. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def counts : Code real 40 :=
  .seq (call firstTwo) (.op (.alu .wordAdd 8 ![6,7]))

structure Counted (w b : ℕ) (a : Layout α) (g : Guide α) (s t : Spine.State)
    (x y : Tree α h) : Prop where
  ready : Ready w b a g t
  left : t.regs 3 = .inl (address a x)
  right : t.regs 4 = .inl (address a y)
  third : t.regs 5 = s.regs 5
  count : t.regs 6 = .inl x.count
  total : t.regs 8 = .inl (x.count+y.count)
  regs : preserved s t
  mem : t.mem = s.mem

theorem counts_spec (ok : Ready w b a g s) (hl : Lives a (view s) x) (hr : Lives a (view s) y)
    (l : s.regs 3 = .inl (address a x)) (r : s.regs 4 = .inl (address a y))
    (len : x.items.length + y.items.length < 2^b) :
    ∃ t, Exec w counts s t 19 ∧ Counted w b a g s t x y := by
  obtain ⟨d,e,both⟩ := firstTwo_spec ok.init ok.arena ok.base l r hl hr len
  obtain ⟨u,read,eq,keep⟩ := invoke e
  subst d
  have le : x.count+y.count < 2^w := by
    rw [← x.length,← y.length]
    exact len.trans_le (Nat.pow_le_pow_right (by decide) ok.arena.wide)
  have ready : Ready w b a g u := ⟨both.start,ok.arena,both.base⟩
  have add := exec_wordAdd (dst := 8) (show u.regs 6 = _ from both.left.size)
    (show u.regs 7 = _ from both.right.size) le
  refine ⟨_,read.seq add,⟨startCall ready 8 (by decide) (by decide) _,both.left.ptr,both.right.ptr,
    both.third,both.left.size,rfl,?_,both.mem⟩⟩
  intro n hn
  simp [Data.set,show n ≠ 8 by omega,keep n hn]

def inspect : Code real 40 := .seq counts choose

theorem inspect_spec [DecidableEq α] {c : Branch α h} {k : α}
    (ok : Ready w b a g s) (ht : h < b) (kids : Children a (view s) c)
    (inner : Guide.BranchOK g k c) (pos : s.regs 34 = .inl i) (fit : i < 2^w)
    (nd : (c.items.map Prod.fst).Nodup) (len : c.items.length < 2^b) :
    ∃ t f, ExecWithin w inspect s t 131 ∧ Selected w b a g f s t (c.partition i) := by
  cases c with
  | two x y =>
    rw [Branch.items,List.length_append] at len
    obtain ⟨l,r,xp,yp,empty⟩ := kids
    obtain ⟨u,e,haveC⟩ := counts_spec (x := x) (y := y) ok l r xp yp len
    obtain ⟨t,run,out⟩ := choose_two haveC.ready ht
      (Present.frame ⟨l,inner.1⟩ haveC.mem) (Present.frame ⟨r,inner.2.1⟩ haveC.mem)
      haveC.left haveC.right (haveC.third.trans empty) ((haveC.regs 34 (by decide)).trans pos)
      fit haveC.count (by omega) (by omega)
    exact ⟨t,g,e.within.seq run,out.before_step haveC.mem (fun n hn => haveC.regs n hn.1)⟩
  | three x y z =>
    have size := len
    rw [Branch.items,List.length_append,List.length_append] at size
    obtain ⟨l,m,r,xp,yp,zp⟩ := kids
    obtain ⟨u,e,haveC⟩ := counts_spec (x := x) (y := y) ok l m xp yp (by omega)
    rw [Branch.items,List.map_append,List.map_append] at nd
    obtain ⟨t,f,run,out⟩ := choose_three (z := z) haveC.ready ht
      (Present.frame ⟨l,inner.1⟩ haveC.mem) (Present.frame ⟨m,inner.2.1⟩ haveC.mem)
      (Present.frame ⟨r,inner.2.2.1⟩ haveC.mem)
      haveC.left haveC.right (haveC.third.trans zp) ((haveC.regs 34 (by decide)).trans pos)
      fit haveC.count haveC.total nd len
    exact ⟨t,f,e.within.seq run,out.before_step haveC.mem (fun n hn => haveC.regs n hn.1)⟩

def cutStep : Code real 40 := .seq (call openBranch) inspect

theorem cutStep_spec [DecidableEq α] {x : Tree α (h+1)} (ok : Ready w b a g s)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x)) (pos : s.regs 34 = .inl i)
    (nd : x.keys.Nodup) (len : x.items.length < 2^b) (atI : i ≤ x.items.length) :
    ∃ t f, ExecWithin w cutStep s t 180 ∧ Selected w b a g f s t (x.children.partition i) := by
  obtain ⟨u,e,ready,kids,keep,edits⟩ := call_open ok len nd tree ptr
  have fit := (atI.trans_lt len).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ok.arena.wide)
  obtain ⟨t,f,run,out⟩ := inspect_spec ready (Nat.lt_of_succ_lt (Rope.height_lt x len))
    kids ((Guide.children _ _).mp tree.inner) ((keep 34 (by decide)).trans pos)
    fit (by rw [Tree.children_items]; exact nd) (by rwa [Tree.children_items])
  have cost_le : cost x.children ≤ 49 := by cases x.children <;> simp [cost]
  rw [← Tree.partition_keys x i] at edits
  exact ⟨t,f,(e.within.seq run).mono (by omega),out.prepend edits (fun n hn => keep n hn.1)⟩

end RAMLib.Algebraic.PathCut
