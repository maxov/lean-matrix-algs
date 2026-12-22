module
public import Algorithms.Machine.Algebraic.Winner
public import Algorithms.Machine.Sequence.PathInstall
public import Algorithms.Machine.Record.Basic

/-! Registers for a branch of a balanced path. Child pointers reside
in 3–5, counts in 6–8 and minima in 9–11. The parent address is one
row beyond the winning child. The log cursor lives in register 12. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup

abbrev Machine := Data real 24
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s : Machine}

def entry (a : Layout α) (h : ℕ) (x : α × ℝ) := (a.addr h x.1,x.2)

theorem lower_entry (a : Layout α) (h : ℕ) (x y : α × ℝ) :
    lower (entry a h x) (entry a h y) = entry a h (lower x y) := by
  simp only [lower,entry]
  split <;> rfl

theorem bump (a : Layout α) (h : ℕ) (x : α) :
    a.addr h x + 2*a.size = a.addr (h+1) x := by
  unfold Layout.addr
  rw [Nat.succ_mul h a.size]; omega

structure Setup (a : Layout α) (p : ℕ) (s : Machine) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  step : s.regs 2 = .inl (2*a.size)
  pos : s.regs 12 = .inl p

structure Child (a : Layout α) (s : Machine) (t : Tree α h) (i j k : Fin 24) : Prop where
  ptr : s.regs i = .inl (a.addr h t.key)
  size : s.regs j = .inl t.count
  val : s.regs k = .inr t.best.2

structure Result (a : Layout α) (s t : Machine) (r : Tree α h) : Prop where
  root : Child a t r 15 17 16
  zero : t.regs 19 = .inr 0
  regs : ∀ i, i.val < 13 ∨ 20 ≤ i.val → t.regs i = s.regs i
  mem : t.mem = s.mem

def finish : Code real 24 :=
  .seq (.op (.alu .wordAdd 15 ![15,2])) (.op (.const 19 (.rational 0)))

def two : Code real 24 :=
  .seq (winner 15 16 3 9 4 10) <|
  .seq (.op (.alu .wordAdd 17 ![6,7])) finish

def three : Code real 24 :=
  .seq (winner 13 14 4 10 5 11) <|
  .seq (winner 15 16 3 9 13 14) <|
  .seq (.op (.alu .wordAdd 18 ![6,7])) <|
  .seq (.op (.alu .wordAdd 17 ![18,8])) finish

variable {x y z : Tree α h}

theorem fit (room : a.room w b) {t : Tree α h} (small : t.items.length < 2^b) :
    (entry a h t.best).1 < 2^w :=
  Nat.lt_of_succ_lt (a.range room h (Rope.height_lt t small) t.key).2

theorem two_spec (setup : Setup a p s) (l : Child a s x 3 6 9) (r : Child a s y 4 7 10)
    (room : a.room w b) (wide : b ≤ w) (len : (Tree.two x y).items.length < 2^b) :
    ∃ t, Exec w two s t 7 ∧ Result a s t (Tree.two x y) := by
  have size := len
  rw [Tree.two_items,List.length_append] at size
  have choose := winner_spec (k := 15) (v := 16) (x := entry a h x.best) (y := entry a h y.best)
    l.ptr l.val r.ptr r.val (by decide) (by decide)
    (fit room (t := x) (by omega)) (fit room (t := y) (by omega))
  rw [lower_entry] at choose
  have ptr : a.addr h (Tree.two x y).key + 2*a.size < 2^w := by
    rw [bump]; exact fit room len
  have total : x.count+y.count < 2^w := by
    rw [← x.length,← y.length]; exact size.trans_le (Nat.pow_le_pow_right (by decide) wide)
  refine ⟨_,thenDo 3 choose <|
    thenDo 2 (exec_wordAdd (u := x.count) (v := y.count) (by exact l.size) (by exact r.size) total) <|
    thenDo 1 (exec_wordAdd (u := a.addr h (Tree.two x y).key) (v := 2*a.size)
      rfl (by exact setup.step) ptr) exec_zero,⟨⟨?_,rfl,rfl⟩,rfl,?_,rfl⟩⟩
  · change Sum.inl (α := ℕ) (β := ℝ) (a.addr h (Tree.two x y).key + 2*a.size) = _
    rw [bump]
  · intro i hi
    simp [Data.set,selected,show i ≠ 19 by omega,show i ≠ 17 by omega,
      show i ≠ 16 by omega,show i ≠ 15 by omega]


theorem three_spec (setup : Setup a p s) (l : Child a s x 3 6 9) (m : Child a s y 4 7 10)
    (r : Child a s z 5 8 11) (room : a.room w b) (wide : b ≤ w)
    (len : (Tree.three x y z).items.length < 2^b) :
    ∃ t, Exec w three s t 12 ∧ Result a s t (Tree.three x y z) ∧
      t.regs 18 = .inl (x.count+y.count) := by
  have size := len
  rw [Tree.three_items,List.length_append,List.length_append] at size
  have choose := winner_spec (k := 13) (v := 14) (x := entry a h y.best) (y := entry a h z.best)
    m.ptr m.val r.ptr r.val (by decide) (by decide)
    (fit room (t := y) (by omega)) (fit room (t := z) (by omega))
  rw [lower_entry] at choose
  have level : h < b := Rope.height_lt x (by omega)
  have ctr : (entry a h (lower y.best z.best)).1 < 2^w :=
    Nat.lt_of_succ_lt (a.range room h level _).2
  have ptr : a.addr h (Tree.three x y z).key + 2*a.size < 2^w := by
    rw [bump]; exact fit room len
  have total : x.count+y.count+z.count < 2^w := by
    rw [← x.length,← y.length,← z.length,Nat.add_assoc]
    exact size.trans_le (Nat.pow_le_pow_right (by decide) wide)
  have second := winner_spec (k := 15) (v := 16) (a := 3) (b := 9) (c := 13) (d := 14)
    (s := selected s 13 14 (entry a h (lower y.best z.best)))
    (x := entry a h x.best) (y := entry a h (lower y.best z.best))
    (by exact l.ptr) (by exact l.val) rfl rfl (by decide) (by decide)
    (fit room (t := x) (by omega)) ctr
  rw [lower_entry] at second
  refine ⟨_,thenDo 8 choose <| thenDo 4 second <|
    thenDo 3 (exec_wordAdd (u := x.count) (v := y.count) (by exact l.size)
      (by exact m.size) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := x.count+y.count) (v := z.count) rfl (by exact r.size) total) <|
    thenDo 1 (exec_wordAdd (u := a.addr h (Tree.three x y z).key) (v := 2*a.size)
      rfl (by exact setup.step) ptr) exec_zero,⟨⟨?_,?_,rfl⟩,rfl,?_,rfl⟩,rfl⟩
  · change Sum.inl (α := ℕ) (β := ℝ) (a.addr h (Tree.three x y z).key + 2*a.size) = _
    rw [bump]
  · exact congrArg Sum.inl (Nat.add_assoc x.count y.count z.count)
  · intro i hi
    simp [Data.set,selected,show i ≠ 19 by omega,show i ≠ 18 by omega,show i ≠ 17 by omega,
      show i ≠ 16 by omega,show i ≠ 15 by omega,show i ≠ 14 by omega,show i ≠ 13 by omega]

end RAMLib.Algebraic.PathNode
