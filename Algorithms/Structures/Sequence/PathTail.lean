module
public import Algorithms.Structures.Sequence.PathNext

/-! Read the last leaf of the saved path and follow its outgoing link, preserving the path pointer. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

variable {A : Shelf α} {next : α → Option α}

def last : Code real 40 :=
  .seq (.op (.copy 15 39)) (call lastLeaf)

theorem last_spec (live : Live w b a A s p) (hr : A.Holds r) (sz : Sized b r)
    (ptr : s.regs 39 = .inl (rootAddr a r)) (top : r.last? = some v) :
    ∃ t, ExecWithin w last s t (21*b+3) ∧ Live w b a A t p ∧
      t.regs 16 = .inl (a.addr 0 v) ∧ t.regs 39 = s.regs 39 ∧ t.mem = s.mem := by
  obtain ⟨g,ok,store⟩ := live.valid
  have h := store.read hr sz
  cases r with
  | empty => cases top
  | full c =>
    have moved := exec_copy (dst := 15) ptr (sz.addr ok.arena)
    let y := s.set 15 (.inl (address a c.tree))
    have ready : Ready w b a g y := startCall ok 15 (by decide) (by decide) _
    have tree : Holds a g y c.tree := (h.frame (t := y) rfl).held
    obtain ⟨u,⟨n,le,e⟩,bank,root,mem⟩ := lastLeaf_spec ready sz.items tree.lives rfl
    obtain ⟨t,run,eq,keep⟩ := invoke e
    subst u
    have same : t.mem = s.mem := mem
    have height := sz.height
    have key : c.tree.val.last = v := Option.some.inj top
    rw [key] at root
    exact ⟨t,⟨_,by omega,moved.seq run⟩,⟨⟨g,bank,store.frame same⟩,
      (keep 24 (by decide)).trans live.stack,live.low,live.room⟩,
      root,keep 39 (by decide),same⟩

def advance : Code real 40 := .seq last follow

theorem advance_spec (live : Live w b a A s p) (hr : A.Holds r) (sz : Sized b r)
    (ptr : s.regs 39 = .inl (rootAddr a r)) (top : r.last? = some v)
    (space : SpaceForLinks w b a p) (links : Links a p next s) :
    ∃ t, ExecWithin w advance s t (21*b+5) ∧ Live w b a A t p ∧
      t.regs 16 = .inl (a.addr 0 v) ∧ t.regs 18 = .inl (ref a (next v)) ∧
      t.regs 39 = s.regs 39 ∧ t.mem = s.mem := by
  obtain ⟨u,e,ok,y,keep,mem⟩ := last_spec live hr sz ptr top
  obtain ⟨t,run,ready,nxt,cur,other,same⟩ := follow_spec ok space
    (links.keep space (fun j _ => congrFun mem j)) y
  exact ⟨t,e.seq run.within,ready,cur.trans y,nxt,other.trans keep,same.trans mem⟩

end RAMLib.Algebraic.PathStore
