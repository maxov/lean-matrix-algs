module
public import Algorithms.Structures.Sequence.CutLeaf

/-! Run both split loops. A nested split preserves the saved frame and the flanking fragments. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

abbrev Traversal (w : ℕ) :=
  Unwind.Trace (instructionSet (M := real) w 40)
    (belowLength 0 26) (belowLength 33 24) descendOne leaf ascendOne

def budget (b h : ℕ) := (550*b+224)*h+13

theorem traversal [DecidableEq α] (ok : Ready w b a g s)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x)) (pos : s.regs 34 = .inl i)
    (nd : x.keys.Nodup) (len : x.items.length < 2^b) (atI : i ≤ x.items.length)
    {lo : ℕ} (sp : s.regs 24 = .inl p) (bottom : s.regs 33 = .inl lo)
    (depth : s.regs 26 = .inl h) (low : limit a b ≤ lo) (le : lo ≤ p)
    (room : p+2*h+2*b < 2^w) :
    ∃ t f, Traversal w s t (budget b h) ∧
      Returned w b a g f s t p (p+2*h+2*b) x.keys (x.divide i) := by
  induction h generalizing s p i g with
  | zero =>
    have fit := (atI.trans_lt len).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ok.arena.wide)
    obtain ⟨t,f,e,out⟩ := leaf_spec ok tree ptr pos sp (Rope.height_lt x len) fit
    have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w)
      (show s.regs 0 = _ from ok.init.setup.zero) depth
    exact ⟨t,f,.stop (test.trans (by simp)) e,out⟩
  | succ h ih =>
    have ht := Rope.height_lt x len
    have fit : h+1 < 2^w := by have := ok.arena.wide; have := Nat.lt_two_pow_self (n := w); omega
    have test := wordLt_eval (Nat.two_pow_pos w) fit (show s.regs 0 = _ from ok.init.setup.zero) depth
    obtain ⟨u,f,e,push⟩ := descendOne_spec ok tree ptr pos nd len atI sp depth
      (low.trans le) (by omega)
    let z := x.children.partition i
    have eq : x.keys = z.left.keys ++ (z.child.keys ++ z.right.keys) :=
      (Tree.partition_keys x i).symm
    have short : x.keys.length < 2^b := by rwa [Tree.keys,List.length_map]
    obtain ⟨_,mid,away,_,_,sz⟩ := Splits.parts (.inl eq) nd
    obtain ⟨child,_,dis,_,_,sz'⟩ := Splits.parts (xs := z.child.keys)
      (ys := z.right.keys) (.inl rfl) mid
    have bound : z.child.items.length < 2^b := by
      have k : z.child.keys.length < 2^b := by omega
      rwa [Tree.keys,List.length_map] at k
    have ix : z.index ≤ z.child.items.length :=
      Branch.partition_bound _ (by rw [Tree.children_items]; exact atI)
    have base := (push.regs 33 (by decide)).trans bottom
    obtain ⟨v,q,go,out⟩ := ih push.ready push.child push.focus push.pos child bound ix push.sp
      base push.depth (by omega) (by omega)
    have left := out.edits.held push.left (show Sized b z.left by unfold Sized; omega)
      (fun _ hx hy => away hx (List.mem_append_left _ hy))
    have right := out.edits.held push.right (show Sized b z.right by unfold Sized; omega) dis.symm
    have frame : Saved a v p z.left z.right :=
      ⟨(out.edits.below p (by omega) (by omega)).trans push.frame.1,
        (out.edits.below _ (by omega) (by omega)).trans push.frame.2⟩
    have more := wordLt_eval (by omega : lo < 2^w) (by omega : p+2 < 2^w)
      ((out.regs 33 (by decide)).trans base) out.sp
    have keys : x.keys = (z.left.keys ++ (z.child.divide z.index).left.keys) ++
        ((z.child.divide z.index).right.keys ++ z.right.keys) := by
      rw [eq,← z.child.divide_keys ix bound,List.append_assoc,List.append_assoc]
    obtain ⟨t,u',run,ret⟩ := ascendOne_spec out.toResult (low.trans le) (by omega)
      (by omega) frame left right keys nd short
    have sub : z.child.keys ⊆ x.keys := by
      rw [eq]
      exact (List.subset_append_left ..).trans (List.subset_append_right ..)
    rw [Tree.partition]
    have cost : budget b (h+1) = 185 + budget b h + (550*b+35) + 4 := by
      unfold budget; rw [Nat.mul_succ]; omega
    rw [cost]
    refine ⟨t,u',.layer (test.trans (by simp)) e go
      (more.trans (by simp [show lo < p+2 by omega])) run,⟨ret.toResult,?_,?_⟩⟩
    · exact (push.edits.mono (Tree.partition_keys x i ▸ List.Subset.refl _) le_rfl (by omega)).trans
        ((out.edits.mono sub (by omega) (by omega)).trans
          (ret.edits.mono (List.Subset.refl _) le_rfl (by omega)))
    intro n hn
    exact (ret.regs n hn).trans ((out.regs n hn).trans (push.regs n hn))

end RAMLib.Algebraic.PathCut
