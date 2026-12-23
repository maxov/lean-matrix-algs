module
public import Algorithms.Machine.IntegerSearch.Count
public import Mathlib.Algebra.Order.Floor.Ring

/-! Count to a field threshold and return its ceiling as a word.
The linear time bound is useful when budgeting for a loop that
will itself run this many times. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] [FloorSemiring K]
    {r w : ℕ} {s : Data (ordered K) r} {u : Fin 5 ↪ Fin r} {x : K}

def wordCeil (u : Fin 5 ↪ Fin r) : Code (ordered K) r :=
  .seq (.op (.const (u 2) (.rational 0))) <|
  .seq (.op (.const (u 3) (.rational 1))) (countUntil (u 0) (u 1) (u 2) (u 3) (u 4))

theorem wordCeil_spec (arg : s.regs (u 0) = .inr x) (one : s.regs (u 1) = .inl 1)
    (fit : ⌈x⌉₊ < 2^w) :
    ∃ t, Exec w (wordCeil u) s t (4*⌈x⌉₊+5) ∧ t.regs (u 4) = .inl ⌈x⌉₊ ∧
      t.regs (u 2) = .inr (⌈x⌉₊:K) ∧ Frame {u 2,u 3,u 4} ∅ s t := by
  let d := (s.set (u 2) (.inr 0)).set (u 3) (.inr 1)
  have start : d.regs (u 2) = .inr ((0:ℕ):K) := by simp [d,Data.set]
  have inc : d.regs (u 3) = .inr 1 := by simp [d,Data.set]
  obtain ⟨t,e,v,k,h⟩ := countUntil_spec (s := d) (arg := u 0) (x := x)
    (one := u 1) (inc := u 3) (count := u 4) (fun i => (i:K))
    (by simp [d,Data.set,arg]) (by simp [d,Data.set,one]) start
    (fun i y f _ => ⟨1,(f.reg (u 3) (by simp)).trans inc,(Nat.cast_succ _).symm⟩)
    (fun _ => Nat.lt_ceil.symm) fit (by simp) (by simp) (by simp)
  rw [show 4*⌈x⌉₊+5 = 1+(1+(4*⌈x⌉₊+3)) by omega]
  refine ⟨_,exec_zero.seq (exec_one.seq e),v,k,?_⟩
  exact ((Frame.set ..).mono (by simp) le_rfl).trans
    (((Frame.set ..).mono (by simp) le_rfl).trans (h.mono (by rintro i (rfl|rfl) <;> simp) le_rfl))

end RAMLib.Algebraic
