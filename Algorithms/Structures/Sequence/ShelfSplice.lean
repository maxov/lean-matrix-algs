module
public import Algorithms.Structures.Sequence.PathShelf

/-! Execute the abstract shelf splice, preserving access to every path through the same parent table. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

variable {A : Shelf α}

theorem Live.splice_run [DecidableEq α] (live : Live w b a A s p)
    (hr : A.Holds r) (hl : A.Holds l)
    (eq : r.items = ls ++ (v,d)::rs) (ptr : s.regs 18 = .inl (a.addr 0 v))
    (ins : s.regs 39 = .inl (rootAddr a l))
    (nd : (l.keys ++ r.keys).Nodup) (len : (l.keys ++ r.keys).length < 2^b) :
    let (B,z) := A.splice b v l
    ∃ t, ExecWithin w splice s t (spliceCost b) ∧ Live w b a B t p ∧
      t.regs 39 = .inl (rootAddr a z) ∧
      t.regs 35 = .inl (rootAddr a (r.chop ls.length).left) ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  obtain ⟨g,ok,store⟩ := live.valid
  have small := len
  rw [List.length_append] at small
  have sl : Sized b l := by unfold Sized; omega
  have sr : Sized b r := by unfold Sized; omega
  obtain ⟨t,f,e,out⟩ := splice_spec ok (store.read hr sr) (store.read hl sl)
    eq ptr ins nd len live.stack live.low live.room
  let c := r.chop ls.length
  let B := (A.splice b v l).1
  let z := (A.splice b v l).2
  have shape : z = (l.fuse c.right).1 := by
    unfold z Shelf.splice
    rw [hr.fetch_at eq sr.items]; rfl
  have all : l.items.length + (ls.length + ((v,d)::rs).length) < 2^b := by
    simpa only [Rope.keys,List.length_map,eq,List.length_append] using small
  obtain ⟨joined,hz,⟨prefixItems,hc⟩,keep⟩ := Shelf.splice_parts hr hl eq nd sr.items
    (by rw [List.length_append]; omega)
  change z.items = _ at joined
  change c.left.items = _ at prefixItems
  have rz : Resident a f t z := shape.symm ▸ out.right
  have sz : Sized b z := by rw [Sized,Rope.keys,List.length_map,joined,List.length_append]; omega
  have sc : Sized b c.left := by rw [Sized,Rope.keys,List.length_map,prefixItems]; omega
  have coverage : Stores a b f t B := by
    refine store.update out.edits keep ?_ ?_
    · intro k hk
      rcases List.mem_append.mp hk with m|m
      · exact ⟨l,m,hl,sl,List.subset_append_left ..⟩
      exact ⟨r,m,hr,sr,List.subset_append_right ..⟩
    intro k hk
    by_cases m : k ∈ c.left.keys
    · exact ⟨c.left,m,hc,sc,out.left⟩
    have rest : k ∈ z.keys := by
      simp only [Rope.keys,joined,prefixItems,eq,List.map_append,List.mem_append] at m hk ⊢
      tauto
    exact ⟨z,rest,hz,sz,rz⟩
  refine ⟨t,e,⟨⟨f,out.ready,coverage⟩,out.sp,live.low,live.room⟩,?_,out.lp,?_⟩
  · change t.regs 39 = .inl (rootAddr a z)
    rw [shape]; exact out.rp
  intro j hj
  exact out.edits.upper j (live.low.trans (by omega)) hj

end RAMLib.Algebraic.PathStore
