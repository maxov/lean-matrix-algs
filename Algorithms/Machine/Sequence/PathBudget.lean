module
public import Algorithms.Foundations.Sequence.Adjust
public import Algorithms.Machine.Sequence.PathTag

/-! Compute how much a path can carry and save the minimum before and after charging the path. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}
variable {k : ℝ} {A : Shelf α}

def budget : Code real 40 :=
  .seq (takeMin 39 9) <|
  .seq (.op (.alu .neg 14 ![39])) <|
  .seq (.op (.copy 33 10)) <| .seq (.op (.copy 34 39)) <|
  .seq (.op (.copy 37 9)) (.op (.alu .add 38 ![9,14]))

def answer (a : Layout α) (s : Spine.State) (i : Fin 40) : Option (α × ℝ) → Prop
  | none => s.regs 33 = .inl 0
  | some (v,d) => s.regs 33 = .inl (a.addr 0 v) ∧ s.regs i = .inr d

structure Charged (a : Layout α) (s : Spine.State) (k : ℝ)
    (before after : Option (α × ℝ)) : Prop where
  first : answer a s 37 before
  last : answer a s 38 after
  amount : s.regs 34 = .inr (capBy k before)

theorem Charged.frame {m n : Option (α × ℝ)} (h : Charged a s k m n)
    (keep : ∀ i : Fin 40, 33 ≤ i.val → i ≠ 39 → t.regs i = s.regs i) :
    Charged a t k m n := by
  obtain ⟨fst,snd,amt⟩ := h
  refine ⟨?_,?_,(keep 34 (by decide) (by decide)).trans amt⟩
  · cases m <;> simp only [answer,keep 33 (by decide) (by decide),
      keep 37 (by decide) (by decide)] at fst ⊢ <;> exact fst
  cases n <;> simp only [answer,keep 33 (by decide) (by decide),
    keep 38 (by decide) (by decide)] at snd ⊢ <;> exact snd

theorem budget_spec (meas : Measured w b a g s t x) (len : x.items.length < 2^b)
    (cap : s.regs 39 = .inr k) :
    let q := min k x.best.2
    ∃ u, Exec w budget t u 7 ∧ Ready w b a g u ∧ u.mem = s.mem ∧
      u.regs 3 = .inl (Spine.address a x) ∧ u.regs 14 = .inr (-q) ∧
      Charged a u k (some x.best) (some (offset (-q) x.best)) ∧
      ∀ i : Fin 40, i = 24 ∨ i = 35 ∨ i = 36 → u.regs i = s.regs i := by
  let q := min k x.best.2
  obtain ⟨v,e,amt,keep⟩ := takeMin_spec w ((meas.fixed 39 (by decide)).trans cap) meas.value
  have key : v.regs 10 = .inl (a.addr 0 x.key) := (keep.reg 10 (by decide)).trans meas.key
  have val : v.regs 9 = .inr x.best.2 := (keep.reg 9 (by decide)).trans meas.value
  have ht := Rope.height_lt x len
  have hi := Nat.lt_of_succ_lt (a.range (room_of_space meas.ready.arena.toSpace)
    0 (by omega : 0 < b) x.key).2
  let u := ((((v.set 14 (.inr (-q))).set 33 (.inl (a.addr 0 x.key))).set 34
    (.inr q)).set 37 (.inr x.best.2)).set 38 (.inr (x.best.2 + -q))
  have stable (i : Fin 40) (h : i.val < 33 ∧ i ≠ 14 ∨ i = 35 ∨ i = 36) :
      u.regs i = t.regs i := by
    rw [← keep.reg i (by simp; omega)]
    simp [u,Data.set,show i ≠ 14 by omega,show i ≠ 33 by omega,show i ≠ 34 by omega,
      show i ≠ 37 by omega,show i ≠ 38 by omega]
  refine ⟨u,thenDo 5 e <| thenDo 4 (exec_neg amt) <| thenDo 3 (exec_copy (by exact key) hi) <|
    thenDo 2 (exec_realCopy (by exact amt)) <| thenDo 1 (exec_realCopy (by exact val)) <|
    exec_add (x := x.best.2) (y := -q) (by exact val) rfl,
    sameRegs meas.ready keep.mem_eq (fun i hi => stable i (by omega)),keep.mem_eq.trans meas.mem,
    (stable 3 (by decide)).trans meas.ptr,rfl,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,?_⟩
  exact fun i hi => (stable i (by omega)).trans (meas.fixed i (by omega))

end RAMLib.Algebraic.PathStore
