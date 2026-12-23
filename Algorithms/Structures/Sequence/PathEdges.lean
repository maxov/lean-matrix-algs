module
public import Algorithms.Structures.Sequence.PathNext
public import Algorithms.Structures.Sequence.PathAdjust

/-! Charge all entries except the final sentinel. Read the split position from the root itself. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def prepare : Code real 40 :=
  .seq (measure 39) <|
  .seq (.op (.copy 15 39)) <| .seq (.op (.alu .wordSub 34 ![6,1])) (.op (.copy 39 32))

theorem Live.prepare_run (live : Live w b a A s p) (hr : A.Holds r) (len : Sized b r)
    (ptr : s.regs 39 = .inl (rootAddr a r)) (cap : s.regs 32 = .inr k)
    (last : r.last? = some v) :
    ∃ t, Exec w prepare s t 16 ∧ Live w b a A t p ∧ t.mem = s.mem ∧
      t.regs 15 = .inl (rootAddr a r) ∧ t.regs 34 = .inl (r.count - 1) ∧ t.regs 39 = .inr k := by
  obtain ⟨g,ok,store⟩ := live.valid
  cases r with
  | empty => cases last
  | full c =>
    obtain ⟨u,e,m⟩ := measure_spec (x := c.tree) ok (store.read hr len).held len.items ptr
    have addr := (m.fixed 39 (by decide)).trans ptr
    have one : u.regs 1 = .inl 1 := m.ready.init.setup.one
    have bound : c.tree.count < 2^w := by
      rw [← c.tree.length]
      exact lt_of_lt_of_le len.items (Nat.pow_le_pow_right (by decide) ok.arena.wide)
    have pos : 1 ≤ c.tree.count := by
      rw [← c.tree.length]
      exact (Nat.two_pow_pos _).trans_le c.tree.leaves
    let t := ((u.set 15 (.inl (rootAddr a (.full c)))).set 34 (.inl (c.tree.count - 1))).set 39 (.inr k)
    have st : Live w b a A u p := ⟨⟨g,m.ready,store.frame m.mem⟩,
      (m.fixed 24 (by decide)).trans live.stack,live.low,live.room⟩
    refine ⟨t,thenDo 3 e <| thenDo 2 (exec_copy addr (len.addr ok.arena)) <|
      thenDo 1 (exec_wordSub (by exact m.count) (by exact one) bound pos) <|
      exec_realCopy (by exact (m.fixed 32 (by decide)).trans cap),
      st.frame rfl ?_,m.mem,rfl,rfl,rfl⟩
    intro i hi
    simp [t,Data.set,show i ≠ 15 by omega,show i ≠ 34 by omega,show i ≠ 39 by omega]

def edges : Code real 40 := .seq prepare adjust

theorem Live.edges_run [DecidableEq α] (live : Live w b a A s p) (hr : A.Holds r)
    (nd : r.keys.Nodup) (len : Sized b r) (ptr : s.regs 39 = .inl (rootAddr a r))
    (cap : s.regs 32 = .inr k) (last : r.last? = some v) :
    let z := A.adjust r (r.count-1) (fun m => -capBy k m)
    ∃ t, ExecWithin w edges s t (16+adjustCost b) ∧ Live w b a z.store t p ∧
      t.regs 39 = .inl (rootAddr a z.path) ∧ Charged a t k z.before z.after ∧
      ∀ j ≥ p+4*b, t.mem j = s.mem j := by
  obtain ⟨u,e,st,mem,root,rank,budget⟩ := live.prepare_run hr len ptr cap last
  obtain ⟨t,h,ok,addr,ans,frame⟩ :=
    st.adjust_run hr root rank budget nd len (by rw [Rope.length]; omega)
  exact ⟨t,e.within.seq h,ok,addr,ans,fun j hj => (frame j hj).trans (congrFun mem j)⟩

end RAMLib.Algebraic.PathStore
