module
public import Algorithms.Machine.Sequence.Concat
public import Algorithms.Foundations.Sequence.Partition

/-! Split a branch into a child to visit and two possibly empty
neighbors. Register 34 holds the position in the selected child. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

abbrev fixed (n : Fin 40) := 24 ≤ n.val ∧ (n.val ≤ 33 ∨ n = 39)

structure Selected (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (z : Partition α h) : Prop where
  ready : Ready w b a f t
  child : Holds a f t z.child
  left : Held a f t z.left
  right : Held a f t z.right
  focus : t.regs 15 = .inl (address a z.child)
  before : t.regs 37 = .inl (rootAddr a z.left)
  after : t.regs 38 = .inl (rootAddr a z.right)
  pos : t.regs 34 = .inl z.index
  edits : Edits a b z.keys g f (view s) (view t)
  regs : ∀ n, fixed n → t.regs n = s.regs n

theorem Selected.prepend (out : Selected w b a f q t u part)
    (e : Edits a b part.keys g f (view s) (view t)) (keep : ∀ n, fixed n → t.regs n = s.regs n) :
    Selected w b a g q s u part := by
  refine ⟨out.ready,out.child,out.left,out.right,out.focus,out.before,out.after,out.pos,
    ?_,fun n hn => (out.regs n hn).trans (keep n hn)⟩
  exact (e.thenDo out.edits).mono (by simp [List.subset_def])

theorem Selected.before_step (out : Selected w b a g q t u part)
    (mem : t.mem = s.mem) (keep : ∀ n, fixed n → t.regs n = s.regs n) :
    Selected w b a g q s u part := out.prepend (.same mem) keep

def select (j k n : Fin 40) : Code real 40 :=
  .seq (.op (.copy 37 j)) <| .seq (.op (.copy 38 k)) (.op (.copy 15 n))

theorem select_spec (ok : Ready w b a g s) (xmem : Holds a g s x) (ht : h < b)
    (lh : Held a g s l) (rh : Held a g s r) (sl : Sized b l) (sr : Sized b r)
    {j k n : Fin 40} (ids : k.val < 37 ∧ n.val < 37)
    (lp : s.regs j = .inl (rootAddr a l)) (rp : s.regs k = .inl (rootAddr a r))
    (xp : s.regs n = .inl (address a x)) (pos : s.regs 34 = .inl i) :
    ∃ t, Exec w (select j k n) s t 3 ∧ Selected w b a g g s t ⟨l,x,r,i⟩ := by
  let d := ((s.set 37 (.inl (rootAddr a l))).set 38 (.inl (rootAddr a r))).set 15 (.inl (address a x))
  have ready : Ready w b a g d := startCall (startCall
    (startCall ok 37 (by decide) (by decide) _) 38 (by decide) (by decide) _)
    15 (by decide) (by decide) _
  refine ⟨d,thenDo 2 (exec_copy lp (sl.addr ok.arena)) <|
    thenDo 1 (exec_copy (n := rootAddr a r) (by simp [Data.set,show k ≠ 37 by omega,rp])
      (sr.addr ok.arena)) <|
    exec_copy (n := address a x) (by simp [Data.set,show n ≠ 37 by omega,show n ≠ 38 by omega,xp])
      (address_fit ok.arena ht x).2,
    ⟨ready,xmem.frame rfl,lh.frame rfl,rh.frame rfl,rfl,rfl,rfl,pos,.same rfl,?_⟩⟩
  intro v hv
  unfold fixed at hv
  simp [d,Data.set,show v ≠ 15 by omega,show v ≠ 37 by omega,show v ≠ 38 by omega]

end RAMLib.Algebraic.PathCut
