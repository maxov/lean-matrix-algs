import Applications.Cut.Nonuniform.Gram.Table
import Applications.Cut.Nonuniform.Digits.Work
import Applications.Cut.Nonuniform.Elimination.Theory.Growth

/-! The matrix starts after its three header words. One saved column
and a short array of digits precede a stack of output columns. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def column (n : ℕ) := 3+n*n
def scratch (n : ℕ) := column n+n
def floorPtr (n k : ℕ) := scratch n+3*k+3
def top (n k : ℕ) := floorPtr n k+3*n*k*n

structure Header (s : Scores.State) (n i : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  dim : s.regs 2 = .inl n
  idx : s.regs 3 = .inl i
  base : s.regs 4 = .inl 3
  len : s.regs 5 = .inl (n*n)
  col : s.regs 6 = .inl (column n)
  buf : s.regs 7 = .inl (scratch n)

theorem Header.keep (h : Header s n i) (f : ∀ r : Fin 28, r < 8 → a.regs r = s.regs r) :
    Header a n i :=
  ⟨(f 0 (by decide)).trans h.zero,(f 1 (by decide)).trans h.one,(f 2 (by decide)).trans h.dim,
    (f 3 (by decide)).trans h.idx,(f 4 (by decide)).trans h.base,(f 5 (by decide)).trans h.len,
    (f 6 (by decide)).trans h.col,(f 7 (by decide)).trans h.buf⟩

theorem Header.low (h : Header s n i) (f : Low s a) : Header a n i :=
  h.keep fun r hr => f r (by omega)

abbrev TableAt (s : Scores.State) (w : ℕ) (A : Fin n → Fin n → ℚ) :=
  ArrayAt s w 3 (flat (Matrix.of A))

def coeff (A : Fin n → Fin n → ℚ) (x : Fin n) := (A x x)⁻¹
abbrev vec (q : ℚ) := Eliminate.squareVector q

def block (A : Fin n → Fin n → ℚ) (x : Fin n) :=
  flat (Matrix.of fun u y => A y x * (vec (coeff A x)).2 u)

theorem depth_le (q : ℚ) : WeightRAM.size q ≤ 2*Digits.depth q := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.lt_pow_succ_log_self (b := 4) (by decide) _

theorem length_le (q : ℚ) (h : Digits.depth q ≤ k) : (vec q).1 ≤ 3*k :=
  (Eliminate.digitVector_correct _ _ (Nat.lt_pow_succ_log_self (b := 4) (by decide)
    (WeightRAM.product q))).1.trans (Nat.mul_le_mul_left _ h)

def price (k : ℕ) := 90*(2*k+1)^2

theorem cost_le (q : ℚ) (h : Digits.depth q ≤ k) : Digits.cost q ≤ price k := by
  have t := (Digits.bound q).trans (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_left
    (Nat.succ_le_succ ((depth_le q).trans (Nat.mul_le_mul_left _ h))) 2))
  unfold Digits.budget at t
  exact le_trans (by omega) t

end SC.GramRAM
