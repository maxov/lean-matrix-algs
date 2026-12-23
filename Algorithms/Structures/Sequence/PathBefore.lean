module
public import Algorithms.Structures.Sequence.PathStore

/-! Split immediately before a given payload. The output fragments agree with the logged shelf operation. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

def splitBefore : Code real 40 := .seq find splitPath

structure Divided (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (p : ℕ) (r : Rope α) (i : ℕ) : Prop where
  ready : Ready w b a f t
  left : Resident a f t (r.chop i).left
  right : Resident a f t (r.chop i).right
  lp : t.regs 35 = .inl (rootAddr a (r.chop i).left)
  rp : t.regs 36 = .inl (rootAddr a (r.chop i).right)
  sp : t.regs 24 = .inl p
  edits : Effect a b r.keys g f s t p (p+4*b)
  other : t.regs 39 = s.regs 39

theorem divide_spec [DecidableEq α] (ok : Ready w b a g s) (h : Resident a g s r)
    (ptr : s.regs 15 = .inl (rootAddr a r)) (pos : s.regs 34 = .inl i)
    (nd : r.keys.Nodup) (len : Sized b r) (atI : i ≤ r.items.length)
    (sp : s.regs 24 = .inl p) (low : limit a b ≤ p) (room : p+4*b < 2^w) :
    ∃ t f, ExecWithin w splitPath s t (800*b^2+4) ∧ Divided w b a g f s t p r i := by
  obtain ⟨t,f,run,out,eff,keep⟩ := splitPath_spec ok h.held ptr pos nd len atI sp low room
  have shape := Rope.chop_correct h.index.ready nd atI len.items
  refine ⟨t,f,run,⟨out.ready,?_,?_,?_,?_,out.sp,eff,keep⟩⟩
  · rw [shape.left]; exact ⟨out.left,out.fst⟩
  · rw [shape.right]; exact ⟨out.right,out.snd⟩
  · rw [shape.left]; exact out.lp
  rw [shape.right]; exact out.rp

theorem splitBefore_spec [DecidableEq α] (ok : Ready w b a g s) (h : Resident a g s r)
    (eq : r.items = ls ++ (v,d)::rs) (ptr : s.regs 18 = .inl (a.addr 0 v))
    (nd : r.keys.Nodup) (len : Sized b r)
    (sp : s.regs 24 = .inl p) (low : limit a b ≤ p) (room : p+4*b < 2^w) :
    ∃ t f, ExecWithin w splitBefore s t (800*b^2+7*b+9) ∧
      Divided w b a g f s t p r ls.length := by
  obtain ⟨u,e,ready,root,rank,mem,stack,other⟩ := find_spec ok h eq len ptr
  obtain ⟨t,f,run,out⟩ := divide_spec ready (h.frame mem) root rank nd len
    (by rw [eq,List.length_append]; omega) (stack.trans sp) low room
  exact ⟨t,f,(e.seq run).mono (by omega),⟨out.ready,out.left,out.right,out.lp,out.rp,out.sp,
    (Effect.same (s := s) mem).trans out.edits,out.other.trans other⟩⟩

end RAMLib.Algebraic.PathStore
