module
public import Algorithms.Structures.Sequence.SpineStack

/-! One step of a boundary descent opens a branch, pushes the
unused children, and advances the current tree pointer. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {side : Side} {r : Branch α h} {d : ℕ}

def choose : Side → Code real 40
  | .left => stash 3 4 5
  | .right => .branch (belowLength 0 5) (stash 5 3 4) (stash 4 3 5)

theorem choose_spec (side : Side) (ok : Ready w b a g s) (ht : h < b)
    (low : limit a b ≤ p) (room : p+2 < 2^w) (fit : d+1 < 2^w)
    (sp : s.regs 24 = .inl p) (depth : s.regs 26 = .inl (d+1))
    (kids : Children a (view s) r) :
    ∃ t, ExecWithin w (choose side) s t 8 ∧
      Stacked w b a g s t p d (focus side r) (siblings side r) := by
  have zero : s.regs 0 = .inl 0 := ok.init.setup.zero
  cases side <;> cases r with
  | two x y =>
    obtain ⟨_,_,l,m,empty⟩ := kids
    first
    | obtain ⟨t,e,out⟩ := stash_spec (x := x) (c := .one y) ok ht low room fit sp depth
        (i := 3) (j := 4) (k := 5) (by decide) l m empty
      exact ⟨t,e.within.mono (by decide),out⟩
    | obtain ⟨t,e,out⟩ := stash_spec (x := y) (c := .one x) ok ht low room fit sp depth
        (i := 4) (j := 3) (k := 5) (by decide) m l empty
      have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) zero
        (show s.regs 5 = .inl 0 from empty)
      exact ⟨t,.branch_neg (test.trans (by simp)) e.within,out⟩
  | three x y z =>
    obtain ⟨_,_,_,l,m,r⟩ := kids
    first
    | obtain ⟨t,e,out⟩ := stash_spec (x := x) (c := .pair y z) ok ht low room fit sp depth
        (i := 3) (j := 4) (k := 5) (by decide) l m r
      exact ⟨t,e.within.mono (by decide),out⟩
    | obtain ⟨t,e,out⟩ := stash_spec (x := z) (c := .pair x y) ok ht low room fit sp depth
        (i := 5) (j := 3) (k := 4) (by decide) r l m
      obtain ⟨pos,le⟩ := address_fit ok.arena ht z
      have test := wordLt_eval (Nat.two_pow_pos w) le zero
        (show s.regs 5 = .inl (address a z) from r)
      exact ⟨t,⟨7,by decide,.branch_pos (test.trans (by simp [pos])) e⟩,out⟩

theorem groups (side : Side) (ok : Children a (view s) r) {k : α}
    (inner : Guide.BranchOK g k r) :
    Holds a g s (focus side r) ∧ Group a g s (siblings side r) := by
  cases r with
  | two x y =>
    have l : Holds a g s x := ⟨ok.1,inner.1⟩
    have m : Holds a g s y := ⟨ok.2.1,inner.2.1⟩
    cases side
    · exact ⟨l,m⟩
    · exact ⟨m,l⟩
  | three x y z =>
    have l : Holds a g s x := ⟨ok.1,inner.1⟩
    have m : Holds a g s y := ⟨ok.2.1,inner.2.1⟩
    have r : Holds a g s z := ⟨ok.2.2.1,inner.2.2.1⟩
    cases side
    · exact ⟨l,m,r⟩
    · exact ⟨r,l,m⟩

def down (side : Side) : Code real 40 := .seq (call openBranch) (choose side)

structure Down (w b : ℕ) (a : Layout α) (g : Guide α) (s t : State)
    (p d : ℕ) (side : Side) (x : Tree α (h+1)) : Prop where
  ready : Ready w b a g t
  tree : Holds a g t (focus side x.children)
  others : Group a g t (siblings side x.children)
  edits : Wrote a b x.keys g g s t p
  upper : ∀ j ≥ p+2, t.mem j = s.mem j
  ptr : t.regs 15 = .inl (address a (focus side x.children))
  next : t.regs 24 = .inl (p+2)
  count : t.regs 26 = .inl d
  frame : FrameAt a t p (siblings side x.children)
  regs : ∀ i : Fin 40, 24 ≤ i.val → i ≠ 24 → i ≠ 26 → t.regs i = s.regs i

theorem down_spec (side : Side) {x : Tree α (h+1)}
    (ok : Ready w b a g s) (len : x.items.length < 2^b) (nd : x.keys.Nodup)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x))
    (low : limit a b ≤ p) (room : p+2 < 2^w) (fit : d+1 < 2^w)
    (sp : s.regs 24 = .inl p) (depth : s.regs 26 = .inl (d+1)) :
    ∃ t, ExecWithin w (down side) s t 57 ∧ Down w b a g s t p d side x := by
  obtain ⟨u,openRun,ready,kids,regs,edits⟩ := call_open ok len nd tree ptr
  have ht := Nat.lt_of_succ_lt (Rope.height_lt x len)
  obtain ⟨t,e,out⟩ := choose_spec side ready ht low room fit
    ((regs 24 (by decide)).trans sp) ((regs 26 (by decide)).trans depth) kids
  obtain ⟨one,other⟩ := groups side kids ((Guide.children _ _).mp tree.inner)
  have wr : Wrote a b [] g g u t p := by
    refine ⟨fun _ _ _ => rfl,?_,fun j _ hj => out.mem j hj⟩
    intro n hn k _ j lo hi
    have := ok.arena.bound _ hn k
    unfold limit Layout.buffer at low
    exact out.mem j (by omega)
  have time : cost x.children ≤ 49 := by cases x.children <;> simp [cost]
  exact ⟨t,(openRun.within.seq e).mono (by omega),
    ⟨out.ready,wr.keep one ht (by simp),wr.group other ht (by simp),
      (Wrote.ofEdits edits).trans (wr.mono (by simp) le_rfl),
      fun j hj => (out.upper j hj).trans (edits.rest j (by omega)),out.ptr,out.next,out.count,out.frame,
      fun i hi h1 h2 => (out.regs i hi h1 h2).trans (regs i hi)⟩⟩

end RAMLib.Algebraic.Spine
