module
public import Algorithms.Machine.Algebraic.Journal.Restore
public import Algorithms.Machine.Algebraic.Spill.Invoke
public import Algorithms.Machine.RAM.Prefix

/-! Run a spilled program with four extra registers. Register 6
is the log cursor, 7 is one, 8 is the log base and 9 is the length
of the prefix that must be restored before returning. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}
variable {r v p k cap fuel : ℕ} {x y : Data (model K less) r}
local notation "start" => p+r
local notation "stop" => p+r+2^w

abbrev low := Registers.initial (by decide : 6 ≤ 10)

structure Active (v p a k z cap fuel : ℕ) (initial : ℕ → ℕ ⊕ K) (s : Data M 10) : Prop where
  one : s.regs 7 = .inl 1
  logBase : s.regs 8 = .inl z
  count : s.regs 9 = .inl k
  size : a+k ≤ z
  valid : ∀ j, a ≤ j → j < a+k → admissible v (s.mem j) = true
  history : ∃ n, s.regs 6 = .inl (z+2*n) ∧ n+fuel ≤ cap ∧ z+2*cap < 2^v ∧
    Saved v a (a+k) z initial n s.mem ∧
    ∀ i, i < p ∨ z+2*n ≤ i → s.mem i = initial i

def Holds (w v p k cap : ℕ) (initial : ℕ → ℕ ⊕ K) (fuel : ℕ) (x : Data M r) (s : Data M 10) :=
  Spill.Holds w v p s.mem x (Registers.view low s) ∧
    Active v p (p+r) k (p+r+2^w) cap fuel initial s

theorem Holds.weaken (h : Holds w v p k cap initial fuel x s) (le : n ≤ fuel) :
    Holds w v p k cap initial n x s := by
  obtain ⟨j,ptr,budget,fit,log,keep⟩ := h.2.history
  exact ⟨h.1,{h.2 with history := ⟨j,ptr,by omega,fit,log,keep⟩}⟩

theorem Holds.advance (h : Holds w v p k cap initial fuel x s)
    (next : Spill.Holds w v p s.mem y (Registers.view low t))
    (regs : ∀ i : Fin 10, 6 ≤ i.val → t.regs i = s.regs i)
    (same : ∀ i, i < k → y.mem i = x.mem i) : Holds w v p k cap initial fuel y t := by
  have sz := h.2.size
  have region (i) (hi : start ≤ i) (lt : i < start+k) : t.mem i = s.mem i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    have small := Nat.lt_of_add_lt_add_left lt
    have fit := small.trans_le (Nat.le_of_add_le_add_left sz)
    exact (next.data j fit).trans ((same j small).trans (h.1.data j fit).symm)
  obtain ⟨j,ptr,budget,fit,log,keep⟩ := h.2.history
  refine ⟨{next with keep := fun _ _ => rfl},
    (regs 7 (by decide)).trans h.2.one,(regs 8 (by decide)).trans h.2.logBase,
    (regs 9 (by decide)).trans h.2.count,sz,?_,j,(regs 6 (by decide)).trans ptr,budget,fit,
    log.keep ?_,fun i hi => (next.keep i (by omega)).trans (keep i hi)⟩
  · intro i le lt
    rw [region i le lt]
    exact h.2.valid i le lt
  intro i hi
  rcases hi with ⟨le,lt⟩|⟨le,lt⟩
  · exact region i le lt
  exact next.keep i (.inr le)

end RAMLib.Algebraic.Journal
