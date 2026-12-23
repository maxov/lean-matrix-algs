module
public import Algorithms.Structures.Sequence.PathShelf
public import Algorithms.Structures.Sequence.PathCharge

/-! Split, charge, and restore an indexed path. Only the prefix participates in the minimum. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def adjust : Code real 40 :=
  .seq splitPath <| .seq charge <| .seq (.op (.copy 25 24)) (attach 35 36 39)

def adjustCost (b : ℕ) := 800*b^2 + 275*b + 52

/-- The inputs are the path pointer in 15, the prefix length in 34 and
the maximum amount in 39. On return 39 holds the rejoined path, 34 the
amount, 33 the winning leaf (zero for the empty prefix), and 37 and 38
the old and new minima when the prefix was nonempty. -/
theorem Live.adjust_run [DecidableEq α] (live : Live w b a A s p)
    (hr : A.Holds r) (ptr : s.regs 15 = .inl (rootAddr a r))
    (pos : s.regs 34 = .inl i) (cap : s.regs 39 = .inr k)
    (nd : r.keys.Nodup) (len : Sized b r) (atI : i ≤ r.items.length) :
    let z := A.adjust r i (fun m => -capBy k m)
    ∃ t, ExecWithin w adjust s t (adjustCost b) ∧ Live w b a z.store t p ∧
      t.regs 39 = .inl (rootAddr a z.path) ∧ Charged a t k z.before z.after ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  obtain ⟨g,ok,store⟩ := live.valid
  let z := A.adjust r i (fun m => -capBy k m)
  let c := r.chop i
  let l := paid c.left k
  have eq := (List.take_append_drop i r.items).symm
  have rank : i = (r.items.take i).length := by rw [List.length_take,min_eq_left atI]
  obtain ⟨_,_,_,keys,hz,keep⟩ := Shelf.adjust_spec hr nd eq rank len.items (fun m => -capBy k m)
  change z.path.keys = r.keys at keys
  obtain ⟨el,er,_⟩ := Rope.chop_spec hr.index.ready nd eq rank len.items
  have split : c.left.keys ++ c.right.keys = r.keys := by
    simp [c,Rope.keys,el,er]
  have all : l.keys ++ c.right.keys = r.keys := by rw [show l.keys = c.left.keys from Rope.keys_shift ..,split]
  have total : (c.left.keys ++ c.right.keys).length < 2^b := split.symm ▸ len
  rw [List.length_append] at total
  have left : Sized b c.left := by unfold Sized; omega
  have right : Sized b c.right := by unfold Sized; omega
  have dis : c.right.keys.Disjoint c.left.keys := by
    have sep := (List.nodup_append.mp (split.symm ▸ nd :
      (c.left.keys ++ c.right.keys).Nodup)).2.2
    exact fun x hx hy => sep x hy x hx rfl
  obtain ⟨u,f,e,out⟩ := divide_spec ok (store.read hr len) ptr pos nd len atI live.stack live.low live.room
  obtain ⟨v,h,bank,held,ed,ans,lp,sp,rp⟩ := charge_spec out.ready out.left left out.lp (out.other.trans cap)
  have eff : Effect a b c.left.keys f f u v p (p+4*b) := .ofEdits ed
  have rhs := out.right.keep eff right dis
  let y := v.set 25 (.inl p)
  have room := live.room
  have cp := exec_copy (dst := 25) (sp.trans out.sp) (by omega : p < 2^w)
  have ready : Ready w b a f y := startCall bank 25 (by decide) (by decide) _
  obtain ⟨t,q,run,res⟩ := attach_spec (i := 35) (j := 36) (k := 39) (l := l) (r := c.right)
    ready (sp.trans out.sp) rfl live.low (by omega) (by decide) (by decide) lp (rp.trans out.rp)
    (held.held.frame rfl) (rhs.held.frame rfl) (all.symm ▸ nd) (by rw [all]; exact len)
  have shape : z.path = (l.cat c.right).1 := (Rope.link_spec held.index.ready rhs.index.ready).1
  have new : Resident a q t z.path := by rw [shape]; exact ⟨res.held,res.index⟩
  have touched : (l.cat c.right).1.keys = r.keys := by rw [Rope.cat_keys,all]
  have sub : c.left.keys ⊆ r.keys := split ▸ List.subset_append_left ..
  have result : Effect a b r.keys g q s t p (p+4*b) :=
    ((out.edits.trans (eff.mono sub le_rfl le_rfl)).trans (Effect.same (t := y) rfl)).trans
      (res.edits.mono (by rw [touched]) le_rfl (by omega))
  have coverage : Stores a b q t z.store := by
    refine store.update result keep (fun x hx => ⟨r,hx,hr,len,List.Subset.refl _⟩) ?_
    exact fun x hx => ⟨z.path,keys.symm ▸ hx,hz,by rw [Sized,keys]; exact len,new⟩
  refine ⟨t,(e.seq (h.seq (cp.within.seq run))).mono (by unfold adjustCost; omega),
    ⟨⟨q,res.ready,coverage⟩,res.sp,live.low,room⟩,?_,ans.frame ?_,?_⟩
  · change t.regs 39 = .inl (rootAddr a z.path)
    rw [shape]; exact res.ptr
  · intro n hn ne
    rw [res.regs n hn ne]
    simp [y,Data.set,show n ≠ 25 by omega]
  exact fun j hj => result.upper j (live.low.trans (by omega)) hj

end RAMLib.Algebraic.PathStore
