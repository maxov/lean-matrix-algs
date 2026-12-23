module
public import Algorithms.Structures.Sequence.PathBudget

/-! Subtract the maximum affordable amount from an optional path in constant time. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def charge : Code real 40 :=
  .branch (belowLength 0 35)
    (.seq (measure 35) (.seq budget (call (push 3))))
    (.seq (.op (.copy 33 0)) (.op (.copy 34 39)))

def paid (r : Rope α) (k : ℝ) := r.shift (-capBy k r.minimum?)

theorem charge_spec (ok : Ready w b a g s) (tree : Resident a g s r) (len : Sized b r)
    (ptr : s.regs 35 = .inl (rootAddr a r)) (cap : s.regs 39 = .inr k) :
    ∃ t, ExecWithin w charge s t 32 ∧ Ready w b a g t ∧
      Resident a g t (paid r k) ∧ Edits a b r.keys g g (view s) (view t) ∧
      Charged a t k r.minimum? (paid r k).minimum? ∧
      t.regs 35 = .inl (rootAddr a (paid r k)) ∧
      t.regs 24 = s.regs 24 ∧ t.regs 36 = s.regs 36 := by
  have zero : s.regs 0 = .inl 0 := ok.init.setup.zero
  have test := wordLt_eval (Nat.two_pow_pos w) (len.addr ok.arena) zero ptr
  unfold paid
  rw [root_shift,Rope.minimum_shift]
  cases r with
  | empty =>
    let t := (s.set 33 (.inl 0)).set 34 (.inr k)
    have run : Exec w charge s t 4 := .branch_neg (test.trans (by simp [rootAddr]))
      ((exec_copy zero (Nat.two_pow_pos w)).seq (exec_realCopy (by exact cap)))
    exact ⟨t,run.within.mono (by decide),sameRegs ok rfl
      (fun j hj => by simp [t,Data.set,show j ≠ 33 by omega,show j ≠ 34 by omega]),
      empty,.same rfl,⟨rfl,rfl,rfl⟩,ptr,rfl,rfl⟩
  | full c =>
    have positive := (address_fit ok.arena len.height c.tree).1
    obtain ⟨u,e,m⟩ := measure_spec (x := c.tree) ok tree.held len.items ptr
    obtain ⟨v,f,bank,mem,addr,delta,result,stable⟩ := budget_spec m len.items cap
    obtain ⟨t,h,ready,live,keep,eff⟩ := push_root bank (tree.frame mem) len addr delta
    have run : Exec w charge s t 32 :=
      .branch_pos (test.trans (by simp [rootAddr,positive])) (e.seq (f.seq h))
    have reg (i : Fin 40) (hi : i = 24 ∨ i = 35 ∨ i = 36) : t.regs i = s.regs i :=
      (keep i (by omega)).trans (stable i hi)
    have ed : Edits a b c.tree.keys g g (view s) (view t) :=
      ⟨eff.guide,fun n hn x hx j lo hi =>
        (eff.cells n hn x hx j lo hi).trans (congrFun mem j),
        fun j hj => (eff.rest j hj).trans (congrFun mem j)⟩
    exact ⟨t,run.within,ready,live,ed,result.frame (fun i hi _ => keep i (by omega)),
      (reg 35 (by decide)).trans ptr,reg 24 (by decide),reg 36 (by decide)⟩

end RAMLib.Algebraic.PathStore
