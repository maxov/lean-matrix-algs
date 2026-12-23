module
public import Algorithms.Structures.Sequence.PathBefore

/-! Splice a saved path before a specified leaf. The detached prefix stays indexed. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

def splice : Code real 40 :=
  .seq splitBefore <| .seq (.op (.copy 25 24)) (attach 39 36 39)

def spliceCost (b : ℕ) := 800*b^2 + 282*b + 25

structure Spliced (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (p : ℕ) (xs : List α) (l r : Rope α) : Prop where
  ready : Ready w b a f t
  left : Resident a f t l
  right : Resident a f t r
  lp : t.regs 35 = .inl (rootAddr a l)
  rp : t.regs 39 = .inl (rootAddr a r)
  sp : t.regs 24 = .inl p
  edits : Effect a b xs g f s t p (p+4*b)

theorem splice_spec [DecidableEq α] (ok : Ready w b a g s)
    (h : Resident a g s r) (other : Resident a g s l)
    (eq : r.items = ls ++ (v,d)::rs) (ptr : s.regs 18 = .inl (a.addr 0 v))
    (ins : s.regs 39 = .inl (rootAddr a l))
    (nd : (l.keys ++ r.keys).Nodup) (len : (l.keys ++ r.keys).length < 2^b)
    (sp : s.regs 24 = .inl p) (low : limit a b ≤ p) (room : p+4*b < 2^w) :
    let c := r.chop ls.length
    ∃ t f, ExecWithin w splice s t (spliceCost b) ∧
      Spliced w b a g f s t p (l.keys++r.keys) c.left (l.fuse c.right).1 := by
  let c := r.chop ls.length
  obtain ⟨nl,nr,sep,_,_,sz⟩ := Splits.parts (xs := l.keys) (ys := r.keys) (.inl rfl) nd
  have fit : Sized b r := by unfold Sized; omega
  obtain ⟨el,er,_⟩ := Rope.chop_spec h.index.ready nr eq rfl fit.items
  have keys : r.keys = c.left.keys ++ c.right.keys := by simp [c,Rope.keys,el,er,eq]
  obtain ⟨u,f,run,out⟩ := splitBefore_spec ok h eq ptr nr fit sp low room
  have saved := other.keep out.edits (by unfold Sized; omega) sep
  let y := u.set 25 (.inl p)
  have cp := exec_copy (dst := 25) out.sp (by omega : p < 2^w)
  have bank : Ready w b a f y := startCall out.ready 25 (by decide) (by decide) _
  have reorder : (c.left.keys ++ (l.keys ++ c.right.keys)).Nodup := by
    rw [keys,← List.append_assoc] at nd
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right c.right.keys).nodup_iff.mpr nd
  obtain ⟨_,both,dis,_,_,total⟩ := Splits.parts (xs := c.left.keys) (ys := l.keys ++ c.right.keys)
    (.inl rfl) reorder
  have size := len
  rw [keys,List.length_append,List.length_append] at size
  have le : (l.keys ++ c.right.keys).length < 2^b := by rw [List.length_append]; omega
  obtain ⟨t,q,e,res⟩ := attach_spec (i := 39) (j := 36) (k := 39) bank out.sp rfl low
    (by omega) (by decide) (by decide) (out.other.trans ins) out.rp
    (saved.held.frame rfl) (out.right.held.frame rfl) both le
  have shape := (Rope.link_spec saved.index.ready out.right.index.ready).1
  have first := (out.left.frame (t := y) rfl).keep res.edits
    (show Sized b c.left by unfold Sized; omega) (by rw [Rope.cat_keys]; exact dis)
  have subset : (l.cat c.right).1.keys ⊆ l.keys ++ r.keys := by
    rw [Rope.cat_keys,keys]
    simp only [List.subset_def,List.mem_append]
    tauto
  change ∃ t f, _ ∧ Spliced _ _ _ _ _ _ _ _ _ _ (l.fuse c.right).1
  rw [show (l.fuse c.right).1 = (l.cat c.right).1 from shape]
  refine ⟨t,q,(run.seq (cp.within.seq e)).mono (by unfold spliceCost; omega),
    ⟨res.ready,first,⟨res.held,res.index⟩,
      (res.regs 35 (by decide) (by decide)).trans out.lp,res.ptr,res.sp,?_⟩⟩
  exact (out.edits.mono (List.subset_append_right ..) le_rfl le_rfl).trans
    ((Effect.same (s := u) (t := y) rfl).trans (res.edits.mono subset le_rfl (by omega)))

end RAMLib.Algebraic.PathStore
