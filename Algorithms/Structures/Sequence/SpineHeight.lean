module
public import Algorithms.Structures.Sequence.SpineFinish

/-! Recover subtree heights from root pointers. The height is the
row index in the two-word parent table. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {k : ℕ} {l : Tree α h} {r : Tree α k}

theorem row (a : Layout α) (x : Tree α h) :
    (address a x - a.start) / (2*a.size) = h := by
  have := (a.label x.key).isLt
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_left_comm h 2]
    unfold address Layout.addr
    omega
  · rw [Nat.mul_left_comm (h+1) 2,Nat.succ_mul h]
    unfold address Layout.addr
    omega

theorem stride_fit (ok : Ready w b a g s) (ht : h < b) (l : Tree α h) :
    0 < 2*a.size ∧ 2*a.size < 2^w := by
  have := (a.label l.key).isLt
  have bound := ok.arena.room
  have mul := Nat.mul_le_mul_right a.size (by omega : 1 ≤ b)
  rw [Nat.one_mul] at mul
  unfold Layout.buffer at bound
  omega

def heights : Code real 40 :=
  .seq (.op (.alu .wordSub 28 ![27,20])) <|
  .seq (.op (.alu .wordDiv 28 ![28,2])) <|
  .seq (.op (.alu .wordSub 29 ![15,20])) (.op (.alu .wordDiv 29 ![29,2]))

structure Enter (w b : ℕ) (a : Layout α) (g : Guide α) (s : State) (p : ℕ)
    (l : Tree α h) (r : Tree α k) : Prop where
  ready : Ready w b a g s
  one : Holds a g s l
  two : Holds a g s r
  left : s.regs 27 = .inl (address a l)
  right : s.regs 15 = .inl (address a r)
  bottom : s.regs 25 = .inl p
  stack : s.regs 24 = .inl p

theorem Enter.frame (ok : Enter w b a g s p l r) (mem : t.mem = s.mem)
    (regs : ∀ i : Fin 40, i.val < 28 → t.regs i = s.regs i) : Enter w b a g t p l r :=
  ⟨sameRegs ok.ready mem (fun i hi => regs i (by omega)),ok.one.frame mem,ok.two.frame mem,
    (regs 27 (by decide)).trans ok.left,(regs 15 (by decide)).trans ok.right,
    (regs 25 (by decide)).trans ok.bottom,(regs 24 (by decide)).trans ok.stack⟩

theorem heights_spec (ok : Enter w b a g s p l r) (hl : h < b) (hr : k < b) :
    ∃ t, Exec w heights s t 4 ∧ Enter w b a g t p l r ∧ t.regs 28 = .inl h ∧
      t.regs 29 = .inl k ∧ t.mem = s.mem ∧ ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i := by
  have left := (address_fit ok.ready.arena hl l).2
  have right := (address_fit ok.ready.arena hr r).2
  obtain ⟨pos,fit⟩ := stride_fit ok.ready hl l
  have base : s.regs 20 = .inl a.start := ok.ready.base
  have step : s.regs 2 = .inl (2*a.size) := ok.ready.init.setup.step
  let u := address a l - a.start
  let v := address a r - a.start
  refine ⟨_,thenDo 3 (exec_wordSub ok.left base left (Nat.le_add_right _ _)) <|
    thenDo 2 (exec_wordDiv (i := u) (j := 2*a.size) rfl (by exact step) (by omega) fit pos) <|
    thenDo 1 (exec_wordSub (i := address a r) (j := a.start)
      (by exact ok.right) (by exact base) right (Nat.le_add_right _ _)) <|
    exec_wordDiv (i := v) (j := 2*a.size) rfl (by exact step) (by omega) fit pos,
    ok.frame rfl ?_,?_,?_,rfl,?_⟩
  · intro i hi
    simp [Data.set,show i ≠ 28 by omega,show i ≠ 29 by omega]
  · exact congrArg Sum.inl (row a l)
  · exact congrArg Sum.inl (row a r)
  · intro i hi
    simp [Data.set,show i ≠ 28 by omega,show i ≠ 29 by omega]

end RAMLib.Algebraic.Spine
