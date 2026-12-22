module
public import Algorithms.Machine.Algebraic.Array

/-! A stack of prior cell values. Restoring duplicate addresses in
reverse order recovers the original interval. The rest of memory
may change freely outside the stack and the protected interval. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}

def Saved (w lo hi base : ℕ) (initial : ℕ → ℕ ⊕ K) : ℕ → (ℕ → ℕ ⊕ K) → Prop
  | 0, mem => ∀ j, lo ≤ j → j < hi → mem j = initial j
  | n+1, mem => ∃ j x, lo ≤ j ∧ j < hi ∧ admissible w x = true ∧
      mem (base+2*n) = .inl j ∧ mem (base+2*n+1) = x ∧
      Saved w lo hi base initial n (Function.update mem j x)

theorem Saved.keep (h : Saved w lo hi base initial n mem)
    (same : ∀ j, lo ≤ j ∧ j < hi ∨ base ≤ j ∧ j < base+2*n → other j = mem j) :
    Saved w lo hi base initial n other := by
  induction n generalizing mem other with
  | zero => exact fun j l u => (same j (.inl ⟨l,u⟩)).trans (h j l u)
  | succ n ih =>
    obtain ⟨j,x,l,u,ok,a,b,rest⟩ := h
    refine ⟨j,x,l,u,ok,(same _ (by omega)).trans a,(same _ (by omega)).trans b,ih rest ?_⟩
    intro i hit
    by_cases eq : i = j
    · simp [eq]
    simp [eq,same i (by omega)]

theorem Saved.push (h : Saved w lo hi base initial n mem) {j : ℕ}
    (l : lo ≤ j) (u : j < hi) (valid : admissible w (mem j) = true)
    (addr : other (base+2*n) = .inl j) (val : other (base+2*n+1) = mem j)
    (same : ∀ i, (lo ≤ i ∧ i < hi ∧ i ≠ j) ∨ base ≤ i ∧ i < base+2*n → other i = mem i) :
    Saved w lo hi base initial (n+1) other := by
  refine ⟨j,mem j,l,u,valid,addr,val,h.keep ?_⟩
  intro i hi
  by_cases eq : i = j
  · simp [eq]
  rw [Function.update_of_ne eq]
  exact same i (by omega)

end RAMLib.Algebraic.Journal
