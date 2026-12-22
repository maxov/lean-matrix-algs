module
public import Algorithms.Machine.Sequence.PathTop
public import Algorithms.Foundations.Sequence.Splice
public import Algorithms.Machine.Sequence.PathSplit

/-! Find an indexed path from the address of one of its leaves. Keep the other path pointer in register 39. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

structure Resident (a : Layout α) (g : Guide α) (s : Spine.State) (r : Rope α) : Prop where
  held : Held a g s r
  index : r.Indexed g

theorem empty : Resident a g s .empty := ⟨trivial,trivial⟩

theorem Resident.frame (h : Resident a g s r) (mem : t.mem = s.mem) : Resident a g t r :=
  ⟨h.held.frame mem,h.index⟩

theorem Resident.keep {stop : ℕ} (h : Resident a g s r) (e : Effect a b xs g f s t p stop)
    (fit : Sized b r) (dis : r.keys.Disjoint xs) : Resident a f t r :=
  ⟨e.held h.held fit dis,e.index h.index dis⟩

def find : Code real 40 :=
  .seq (call findRoot) (.op (.copy 34 3))

theorem find_spec (ok : Ready w b a g s) (h : Resident a g s r)
    (eq : r.items = ls ++ (v,d)::rs) (len : Sized b r) (ptr : s.regs 18 = .inl (a.addr 0 v)) :
    ∃ t, ExecWithin w find s t (7*b+5) ∧ Ready w b a g t ∧
      t.regs 15 = .inl (rootAddr a r) ∧ t.regs 34 = .inl ls.length ∧
      t.mem = s.mem ∧ t.regs 24 = s.regs 24 ∧ t.regs 39 = s.regs 39 := by
  cases r with
  | empty => simp at eq
  | full c =>
    have loc : c.tree.keys[ls.length]? = some v := by
      change (List.map Prod.fst (Rope.full c).items)[ls.length]? = _
      rw [eq,List.map_append,List.getElem?_append_right (by simp)]
      simp
    obtain ⟨u,e,bank,root,rank,mem⟩ := findRoot_spec (x := c.tree) ok len.items h.index loc ptr
    obtain ⟨y,run,ey,keep⟩ := invoke e
    subst u
    have sz := len.items
    rw [eq,List.length_append] at sz
    have ht := len.height
    have fit : ls.length < 2^w :=
      lt_of_lt_of_le (by omega : ls.length < 2^b) (Nat.pow_le_pow_right (by decide) ok.arena.wide)
    have cp := exec_copy (dst := 34) (show y.regs 3 = .inl ls.length from rank) fit
    exact ⟨_,(run.within.seq cp.within).mono (by omega),startCall (s := y) bank 34
      (by decide) (by decide) _,root,rfl,mem,keep 24 (by decide),keep 39 (by decide)⟩

end RAMLib.Algebraic.PathStore
