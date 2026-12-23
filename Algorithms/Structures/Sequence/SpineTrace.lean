module
public import Algorithms.Structures.Sequence.SpineUp

/-! Proof of the two loops that descend and rebuild the boundary
of the taller tree. The recursive invariant protects the sibling
records and all frames below the current level. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {k d : ℕ} {small : Tree α k} {large : Tree α (k+d)}

def Splits (zs xs ys : List α) := zs = xs++ys ∨ zs = ys++xs

theorem Splits.parts {zs : List α} (eq : Splits zs xs ys) (nd : zs.Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ xs.Disjoint ys ∧ xs ⊆ zs ∧ ys ⊆ zs ∧
      xs.length + ys.length = zs.length := by
  have both : (xs++ys).Nodup := by
    rcases eq with rfl | rfl
    · exact nd
    exact List.nodup_append_comm.mpr nd
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp both
  refine ⟨l,r,fun _ hx hy => dis _ hx _ hy rfl,?_⟩
  rcases eq with rfl|rfl
  · exact ⟨List.subset_append_left ..,List.subset_append_right ..,(List.length_append).symm⟩
  exact ⟨List.subset_append_right ..,List.subset_append_left ..,by simp [Nat.add_comm]⟩

theorem split_descend (side : Side) (small : Tree α k) (d : ℕ) (large : Tree α (k+d)) :
    Splits (groupKeys (descend side small d large)) small.keys large.keys := by
  cases side with
  | left =>
    left
    rw [descend_left,groupKeys,(prepend_spec ..).1,List.map_append]
    rfl
  | right =>
    right
    rw [descend_right,groupKeys,(append_spec ..).1,List.map_append]
    rfl

theorem split_rebuild (side : Side) (l r : Carry α h) :
    Splits (groupKeys (rebuild side l r)) (groupKeys l) (groupKeys r) := by
  cases side
  · exact .inl (group_combine ..)
  · exact .inr (group_combine ..)

def base : Side → Code real 40
  | .left => output 27 15
  | .right => output 15 27

theorem base_spec (side : Side) (ok : Ready w b a g s) (ht : h < b)
    (one : Holds a g s x) (two : Holds a g s y)
    (xp : s.regs 27 = .inl (address a x)) (yp : s.regs 15 = .inl (address a y))
    (sp : s.regs 24 = .inl p) :
    ∃ t, Exec w (base side) s t 2 ∧ Up w b a g g s t p (start side x y) := by
  let c := start side x y
  let t := (s.set 28 (.inl (first a c))).set 29 (.inl (second a c))
  have regs (n : Fin 40) (hn : n ≠ 28) (hj : n ≠ 29) : t.regs n = s.regs n := by
    simp [t,Data.set,hn,hj]
  have xFit := (address_fit ok.arena ht x).2
  have yFit := (address_fit ok.arena ht y).2
  refine ⟨t,?_,⟨sameRegs ok rfl (fun i hi => regs i (by omega) (by omega)),?_,
    (by cases side <;> trivial),⟨rfl,rfl⟩,.same rfl,fun _ _ _ => rfl,sp,rfl,
    fun n hn => regs n (by omega) (by omega)⟩⟩
  · cases side
    · exact (exec_copy xp xFit).seq (exec_copy (n := address a y) (by exact yp) yFit)
    · exact (exec_copy yp yFit).seq (exec_copy (n := address a x) (by exact xp) xFit)
  · cases side
    · exact ⟨one.frame rfl,two.frame rfl⟩
    · exact ⟨two.frame rfl,one.frame rfl⟩

abbrev Trace (w : ℕ) (side : Side) :=
  Unwind.Trace (instructionSet (M := real) w 40)
    (belowLength 0 26) (belowLength 25 24) (down side) (base side) (up side)


theorem trace [DecidableEq α] (side : Side) (ok : Ready w b a g s)
    (one : Holds a g s small) (two : Holds a g s large)
    (nd : (groupKeys (descend side small d large)).Nodup)
    (len : (groupKeys (descend side small d large)).length < 2^b)
    (xp : s.regs 27 = .inl (address a small)) (yp : s.regs 15 = .inl (address a large))
    {lo : ℕ} (sp : s.regs 24 = .inl p) (bottom : s.regs 25 = .inl lo)
    (depth : s.regs 26 = .inl d) (low : limit a b ≤ lo) (le : lo ≤ p)
    (room : p+2*d < 2^w) :
    ∃ t f, Trace w side s t (275*d+4) ∧ Up w b a g f s t p (descend side small d large) := by
  induction d generalizing s p with
  | zero =>
    have sz := ((split_descend side small 0 large).parts nd).2.2.2.2.2
    have ht := Rope.height_lt small (w := b) (by rw [Tree.keys,List.length_map] at sz; omega)
    have pos := Nat.two_pow_pos w
    have test := wordLt_eval pos pos (show s.regs 0 = _ from ok.init.setup.zero) depth
    obtain ⟨t,e,done⟩ := base_spec side ok ht one two xp yp sp
    exact ⟨t,g,.stop (test.trans (by simp)) e.within,done⟩
  | succ d ih =>
    obtain ⟨_,ndT,dis,_,sub,sz⟩ := (split_descend side small (d+1) large).parts nd
    have fits : large.items.length < 2^b := by
      rw [Tree.keys,Tree.keys,List.length_map,List.length_map] at sz
      omega
    have ht := Rope.height_lt large fits
    have fit : d+1 < 2^w := by have := ok.arena.wide; have := Nat.lt_two_pow_self (n := w); omega
    have test := wordLt_eval (Nat.two_pow_pos w) fit (show s.regs 0 = _ from ok.init.setup.zero) depth
    obtain ⟨u,e,pushed⟩ := down_spec side ok fits ndT two yp (low.trans le) (by omega) fit sp depth
    rw [descend] at nd len sub
    let l := descend side small d (focus side large.children)
    let r := siblings side large.children
    obtain ⟨ndL,_,apart,inside,_,sum⟩ := (split_rebuild side l r).parts nd
    change (groupKeys (rebuild side l r)).length < 2^b at len
    have short : (groupKeys l).length < 2^b := by omega
    have fixed (i : Fin 40) (hi : i = 25 ∨ i = 27 ∨ 33 ≤ i.val) :=
      pushed.regs i (by omega) (by omega) (by omega)
    have still := pushed.edits.keep one (by omega) dis
    obtain ⟨v,f,nested,out⟩ := ih pushed.ready still pushed.tree ndL short
      ((fixed 27 (by decide)).trans xp) pushed.ptr pushed.next ((fixed 25 (by decide)).trans bottom)
      pushed.count (by omega) (by omega)
    have tail := out.edits.group pushed.others (Nat.lt_of_succ_lt ht) apart.symm
    have stack := pushed.frame.keep out.edits (low.trans le)
    have baseEq := out.base.trans ((fixed 25 (by decide)).trans bottom)
    have more := wordLt_eval (by omega : lo < 2^w) (by omega : p+2 < 2^w) baseEq out.sp
    obtain ⟨t,q,run,ret⟩ := up_spec side out.ready (Nat.lt_of_succ_lt ht) out.sp (by omega) stack
      out.group tail out.ptrs nd (by rw [groupKeys,List.length_map] at len; exact len)
    rw [descend,show 275*(d+1)+4 = 57+(275*d+4)+214+4 by omega]
    refine ⟨t,q,.layer (test.trans (by simp)) e nested (more.trans (by simp [show lo < p+2 by omega])) run,
      ⟨ret.ready,ret.group,ret.closed,ret.ptrs,?_,?_,ret.sp,
        ret.base.trans (out.base.trans (fixed 25 (by decide))),?_⟩⟩
    · exact (pushed.edits.mono sub le_rfl).trans
        ((out.edits.mono inside (by omega)).trans ret.edits)
    · intro j hj hi
      change p + 2*(k+(d+1)) ≤ j at hi
      exact (ret.upper j hj hi).trans ((out.upper j hj (by omega)).trans (pushed.upper j (by omega)))
    · intro i hi
      exact (ret.fixed i hi).trans ((out.fixed i hi).trans (fixed i (by omega)))

end RAMLib.Algebraic.Spine
