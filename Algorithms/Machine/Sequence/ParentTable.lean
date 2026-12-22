module
public import Algorithms.Machine.Sequence.PathLookup
public import Algorithms.Foundations.Sequence.Writes

/-! A packed array of parent records indexed by height and payload.
Each write stores two words and preserves all other slots. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathLookup
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {α : Type} {b n m w base : ℕ} {g : Guide α}
  {x y : α} {s : State}

structure Layout (α : Type) where
  start : ℕ
  positive : 0 < start
  size : ℕ
  label : α ↪ Fin size

namespace Layout

def addr (a : Layout α) (n : ℕ) (x : α) :=
  a.start + 2*(n*a.size + (a.label x).val)

def room (a : Layout α) (w b : ℕ) := a.start + 2*(b*a.size) ≤ 2^w

theorem range (a : Layout α) (fit : a.room w b) (n : ℕ) (hn : n < b) (x : α) :
    0 < a.addr n x ∧ a.addr n x + 1 < 2^w := by
  have upper := Nat.mul_le_mul_right a.size hn
  rw [Nat.succ_mul] at upper
  have := (a.label x).isLt
  have := a.positive
  unfold room at fit
  unfold addr
  omega

theorem unique (a : Layout α) (eq : a.addr n x = a.addr m y) : n = m ∧ x = y := by
  unfold addr at eq
  have hx := (a.label x).isLt
  have hy := (a.label y).isLt
  have level : n = m := by
    rcases lt_trichotomy n m with h|h|h
    · have := Nat.mul_le_mul_right a.size h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    have := Nat.mul_le_mul_right a.size h
    rw [Nat.succ_mul] at this
    omega
  subst n
  exact ⟨rfl,a.label.injective (Fin.ext (by omega))⟩

theorem separate (a : Layout α) (n m : ℕ) (x y : α) : a.addr n x ≠ a.addr m y + 1 := by
  unfold addr
  omega

end Layout

def writePair : Code real 7 :=
  .seq (storeAt 4 2 2 0) (storeAt 5 2 2 1)

structure Inputs (a : Layout α) (u : Write α) (s : State) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  addr : s.regs 2 = .inl (a.addr u.level u.key)
  parent : s.regs 4 = .inl (next a.addr u.level u.parent).1
  off : s.regs 5 = .inl (next a.addr u.level u.parent).2

def Fits (b w : ℕ) (u : Write α) :=
  u.level < b ∧ ∀ x d, u.parent = some (x,d) → u.level+1 < b ∧ d < 2^w

variable {a : Layout α} {u : Write α}

theorem Fits.words (ok : Fits b w u) (room : a.room w b) :
    (next a.addr u.level u.parent).1 < 2^w ∧ (next a.addr u.level u.parent).2 < 2^w := by
  cases e : u.parent with
  | none => simp [next]
  | some pair =>
    obtain ⟨x,d⟩ := pair
    obtain ⟨lt,fit⟩ := ok.2 x d e
    exact ⟨(Nat.le_succ _).trans_lt (a.range room _ lt x).2,fit⟩

theorem write_spec [DecidableEq α] (table : Stored w b a.addr g s)
    (room : a.room w b) (ok : Fits b w u) (input : Inputs a u s) :
    ∃ t, Exec w writePair s t 4 ∧ Stored w b a.addr (g.put u) t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧ t.regs 3 = s.regs 3 ∧ t.regs 6 = s.regs 6 ∧
      ∀ j, j ≠ a.addr u.level u.key → j ≠ a.addr u.level u.key + 1 → t.mem j = s.mem j := by
  have range := (table.range _ ok.1 u.key).2
  obtain ⟨fp,fd⟩ := ok.words room
  refine ⟨_,thenDo 2
    (exec_storeWordAt input.addr input.zero (by omega) (by decide) input.parent fp) <|
    exec_storeWordAt (a := a.addr u.level u.key) (i := 1) (by rfl)
      (by exact input.one) range (by decide) (by exact input.off) fd,⟨table.range,?_,?_⟩,rfl,rfl,rfl,rfl,?_⟩
  · intro n hn x
    have dis := a.separate n u.level x u.key
    by_cases eq : a.addr n x = a.addr u.level u.key
    · obtain ⟨rfl,rfl⟩ := a.unique eq
      simp [Data.write,Data.set,Guide.put]
    have ne : ¬(n = u.level ∧ x = u.key) := by rintro ⟨rfl,rfl⟩; exact eq rfl
    simp [Data.write,Data.set,Guide.put,ne,eq,dis,table.ptr n hn x]
  · intro n hn x
    have dis := (a.separate u.level n u.key x).symm
    by_cases eq : a.addr n x = a.addr u.level u.key
    · obtain ⟨rfl,rfl⟩ := a.unique eq
      simp [Data.write,Data.set,Guide.put]
    have ne : ¬(n = u.level ∧ x = u.key) := by rintro ⟨rfl,rfl⟩; exact eq rfl
    simp [Data.write,Data.set,Guide.put,ne,eq,dis,table.off n hn x]
  · intro j ne diff
    simp [Data.write,Data.set,ne,diff]

end RAMLib.Algebraic.PathLookup
