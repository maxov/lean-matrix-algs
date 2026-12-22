module
public import Algorithms.Machine.IntegerSearch.Doubling
public import Mathlib.Data.Nat.Cast.Order.Field

/-! Halve the power while preserving the half-open bracket (low, low+power].
All intermediate values except the input are integers in the field. -/
@[expose] public section
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r w n : ℕ} {s d : Data (ordered K) r} {u : Fin 7 ↪ Fin r} {x : K} {square : Bool}

def halve (u : Fin 7 ↪ Fin r) (square : Bool) : Code (ordered K) r :=
  .seq (.op (.alu .div (u 4) ![u 4,u 2])) <| .seq (.op (.alu .add (u 6) ![u 3,u 4])) <|
    .seq (probe u square 6) (replaceIf (.test .lt ![u 5,u 0]) (u 3) (u 6))

def narrow (u : Fin 7 ↪ Fin r) (square : Bool) : Code (ordered K) r :=
  .loop (.test .lt ![u 1,u 4]) (halve u square)

structure Bracket (u : Fin 7 ↪ Fin r) (x : K) (n j : ℕ) (s : Data (ordered K) r) : Prop
    extends Fixed u s x where
  power : s.regs (u 4) = .inr ((2^j : ℕ) : K)
  low : ∃ l : ℕ, s.regs (u 3) = .inr (l : K) ∧ l < n ∧ n ≤ l+2^j

theorem halve_spec {j : ℕ} (w : ℕ) (cut : Cutoff square x n) (h : Bracket u x n (j+1) s) :
    ∃ d, Exec w (halve u square) s d 5 ∧ Bracket u x n j d := by
  obtain ⟨l,hl,lo,hi⟩ := h.low
  let t := l+2^j
  let a := s.set (u 4) (.inr (((2^(j+1) : ℕ) : K) / 2))
  have half : a.regs (u 4) = .inr ((2^j : ℕ) : K) := by
    simp [a,Data.set,pow_succ,mul_div_cancel_right₀ _ (two_ne_zero (α := K))]
  have left : a.regs (u 3) = .inr (l : K) := by simp [a,Data.set,hl]
  let b := a.set (u 6) (.inr ((l : K) + ((2^j : ℕ) : K)))
  have mid : b.regs (u 6) = .inr (t : K) := by simp [b,t,Data.set]
  have one : b.regs (u 1) = .inr 1 := by simp [b,a,Data.set,h.one]
  let c := b.set (u 5) (.inr (value square (t : K)))
  have z : c.regs (u 5) = .inr (value square (t : K)) := by simp [c,Data.set]
  have input : c.regs (u 0) = .inr x := by simp [c,b,a,Data.set,h.input]
  have low : c.regs (u 3) = .inr (l : K) := by simp [c,b,Data.set,left]
  have probeVal : c.regs (u 6) = .inr (t : K) := by simp [c,Data.set,mid]
  obtain ⟨v,run,out,fr⟩ := replaceIf_spec low probeVal (lt_eval w z input)
  have step : Exec w (halve u square) s v 5 :=
    thenDo 4 (exec_div h.power h.two two_ne_zero) <|
    thenDo 3 (exec_add left half) <| thenDo 2 (probe_spec w square 6 one mid) run
  refine ⟨_,step,⟨⟨(fr.reg _ (by simp)).trans input,?_,?_⟩,?_,?_⟩⟩
  · rw [fr.reg _ (by simp)]
    simp [c,Data.set,one]
  · rw [fr.reg _ (by simp)]
    simp [c,b,a,Data.set,h.two]
  · rw [fr.reg _ (by simp)]
    simp [c,b,Data.set,half]
  · rw [pow_succ] at hi
    by_cases lt : t < n
    · rw [ite_eq_left ((cut _).mpr lt)] at out
      exact ⟨t,out,lt,by dsimp [t]; omega⟩
    · rw [ite_eq_right (mt (cut _).mp lt)] at out
      exact ⟨l,out,lo,not_lt.mp lt⟩

theorem narrow_spec (w : ℕ) (cut : Cutoff square x n) {j : ℕ} (h : Bracket u x n j s) :
    ∃ d, Exec w (narrow u square) s d (7*j+2) ∧ Bracket u x n 0 d := by
  induction j generalizing s with
  | zero =>
    have test := lt_eval w h.one h.power
    exact ⟨s,.loop_exit (test.trans (by simp)),h⟩
  | succ j ih =>
    have pos : (1 : K) < ((2^(j+1) : ℕ) : K) := by
      exact_mod_cast Nat.one_lt_two_pow (by omega : j+1 ≠ 0)
    obtain ⟨a,step,ha⟩ := halve_spec w cut h
    obtain ⟨d,loop,hd⟩ := ih ha
    rw [show 7*(j+1)+2 = 5+(7*j+2)+2 by omega]
    have test := lt_eval w h.one h.power
    rw [decide_eq_true pos] at test
    exact ⟨_,.loop_iter test step loop,hd⟩

end RAMLib.Algebraic.IntegerSearch
