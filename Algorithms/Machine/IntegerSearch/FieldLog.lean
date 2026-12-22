module

public import Algorithms.Machine.IntegerSearch.Count
public import Mathlib.Algebra.Order.Floor.Ring

/-! Count field doublings until a threshold is reached. Only the exponent
must fit a word. The running power remains a field element. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] [FloorSemiring K]
    {r w : ℕ} {s : Data (ordered K) r} {arg one value count : Fin r} {x : K}

def fieldClog (arg one value count : Fin r) : Code (ordered K) r :=
  .seq (.op (.const value (.rational 1))) (countUntil arg one value value count)

theorem fieldClog_spec (input : s.regs arg = .inr x) (unit : s.regs one = .inl 1)
    (fit : Nat.clog 2 ⌈x⌉₊ < 2^w) (ne : count ≠ value)
    (a : arg ∉ ({count,value} : Set (Fin r))) (o : one ∉ ({count,value} : Set (Fin r))) :
    let n := Nat.clog 2 ⌈x⌉₊
    ∃ t, Exec w (fieldClog arg one value count) s t (4*n+4) ∧
      t.regs count = .inl n ∧ t.regs value = .inr (2^n) ∧ Frame {count,value} ∅ s t := by
  intro n
  let y := s.set value (.inr 1)
  have ai : y.regs arg = .inr x := by
    have : arg ≠ value := by simp at a; exact a.2
    simp [y,Data.set,this,input]
  have oi : y.regs one = .inl 1 := by
    have : one ≠ value := by simp at o; exact o.2
    simp [y,Data.set,this,unit]
  have cut (i : ℕ) : (2:K)^i < x ↔ i < n := by
    rw [Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil]
    simp
  obtain ⟨t,run,ct,pow,fr⟩ := countUntil_spec (s := y) (count := count) (inc := value)
    (value := value) (fun i => (2:K)^i) ai oi (by rw [pow_zero]; simp [y,Data.set])
    (fun i d _ h => ⟨_,h,by rw [pow_succ,mul_two]⟩) cut fit ne a o
  rw [show 4*n+4 = 1+(4*n+3) by omega]
  exact ⟨_,exec_one.seq run,ct,pow,((Frame.set ..).mono (by simp) le_rfl).trans fr⟩

end RAMLib.Algebraic
