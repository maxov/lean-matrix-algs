module
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Order
public import Algorithms.Machine.RAM.Realization
public import Mathlib.Data.Nat.Log

/-! Locate an integer threshold by field arithmetic. Candidates, including
the first power of two at or beyond the threshold, need no word bound. -/
@[expose] public section
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [LinearOrder K]
    {r w n : ℕ} {s d : Data (ordered K) r} {u : Fin 7 ↪ Fin r} {x : K} {square : Bool}

def value (square : Bool) (a : K) : K := a * (if square then a else 1)

def Cutoff (square : Bool) (x : K) (n : ℕ) : Prop := ∀ j : ℕ, value square (j : K) < x ↔ j < n

structure Fixed (u : Fin 7 ↪ Fin r) (s : Data (ordered K) r) (x : K) : Prop where
  input : s.regs (u 0) = .inr x
  one : s.regs (u 1) = .inr 1
  two : s.regs (u 2) = .inr 2

def probe (u : Fin 7 ↪ Fin r) (square : Bool) (i : Fin 7) : Code (ordered K) r :=
  .op (.alu .mul (u 5) ![u i,if square then u i else u 1])

theorem probe_spec {z : K} (w : ℕ) (square : Bool) (i : Fin 7) (one : s.regs (u 1) = .inr 1)
    (arg : s.regs (u i) = .inr z) :
    Exec w (probe u square i) s (s.set (u 5) (.inr (value square z))) 1 := by
  cases square
  · exact exec_mul arg one
  · exact exec_mul arg arg

def widenStep (u : Fin 7 ↪ Fin r) (square : Bool) : Code (ordered K) r :=
  .seq (.op (.alu .add (u 4) ![u 4,u 4])) (probe u square 4)

def grow (u : Fin 7 ↪ Fin r) (square : Bool) : Code (ordered K) r :=
  .loop (.test .lt ![u 5,u 0]) (widenStep u square)

structure Level (u : Fin 7 ↪ Fin r) (square : Bool) (x : K) (i : ℕ)
    (s : Data (ordered K) r) : Prop extends Fixed u s x where
  low : s.regs (u 3) = .inr 0
  power : s.regs (u 4) = .inr ((2^i : ℕ) : K)
  check : s.regs (u 5) = .inr (value square ((2^i : ℕ) : K))

theorem widen_spec {i : ℕ} (w : ℕ) (h : Level u square x i s) :
    ∃ d, Exec w (widenStep u square) s d 2 ∧ Level u square x (i+1) d := by
  let a := s.set (u 4) (.inr (((2^i : ℕ) : K) + ((2^i : ℕ) : K)))
  have pow : a.regs (u 4) = .inr ((2^(i+1) : ℕ) : K) := by
    simp [a,Data.set,pow_succ,mul_two]
  have one : a.regs (u 1) = .inr 1 := by simp [a,Data.set,h.one]
  refine ⟨_,(exec_add (dst := u 4) h.power h.power).seq (probe_spec w square 4 one pow),
    ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩ <;>
    simp [Data.set,h.input,h.one,h.two,h.low,pow_succ,mul_two]

theorem grow_spec (w : ℕ) (cut : Cutoff square x n) (h : Level u square x 0 s) :
    ∃ d, Exec w (grow u square) s d (4*Nat.clog 2 n+2) ∧
      Level u square x (Nat.clog 2 n) d := by
  suffices ∀ j i, i+j = Nat.clog 2 n → ∀ a, Level u square x i a →
      ∃ d, Exec w (grow u square) a d (4*j+2) ∧ Level u square x (Nat.clog 2 n) d from
    this _ 0 (Nat.zero_add _) s h
  intro j
  induction j with
  | zero =>
    intro i hi a ha
    rw [Nat.add_zero] at hi
    subst i
    have test := lt_eval w ha.check ha.input
    rw [decide_eq_false (mt (cut _).mp (Nat.le_pow_clog Nat.one_lt_two n).not_gt)] at test
    exact ⟨a,.loop_exit test,ha⟩
  | succ j ih =>
    intro i hi a ha
    obtain ⟨b,step,hb⟩ := widen_spec w ha
    obtain ⟨d,tail,hd⟩ := ih (i+1) (by omega) b hb
    have lt := Nat.pow_lt_of_lt_clog (show i < Nat.clog 2 n by omega)
    rw [show 4*(j+1)+2 = 2+(4*j+2)+2 by omega]
    have test := lt_eval w ha.check ha.input
    rw [decide_eq_true ((cut _).mpr lt)] at test
    exact ⟨_,.loop_iter test step tail,hd⟩

end RAMLib.Algebraic.IntegerSearch
