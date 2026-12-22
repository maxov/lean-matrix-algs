module
public import Algorithms.Machine.Algebraic.Exchange.Run
public import Algorithms.Machine.Algebraic.Journal.Invoke

/-! Place a journaled prefix in a reusable, distant memory region.
The caller may keep other data between the temporary workspace
and this region. Even the unused local prefix is unchanged. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

variable {v m : ℕ} {d : Data (model K less) m}

def memory (p q k : ℕ) (mem : ℕ → ℕ ⊕ K) := mem ∘ atIndex p q k

theorem before (sep : p+k ≤ q) (lt : j < p) : atIndex p q k j = j := by
  simp [atIndex,show j < q by omega,lt]

theorem inside (sep : p+k ≤ q) (lt : j < k) : atIndex p q k (p+j) = q+j := by
  unfold atIndex
  split_ifs <;> omega

theorem gap (lo : p+k ≤ j) (hi : j < q) : atIndex p q k j = j := by
  unfold atIndex
  split_ifs <;> omega

structure Returned (w p k n : ℕ) (initial : ℕ → ℕ ⊕ K) (y : Data M r)
    (mem : ℕ → ℕ ⊕ K) : Prop where
  slots : ∀ i, mem (p+i.val) = y.regs i
  data : ∀ j, k ≤ j → j < 2^w → mem (p+r+j) = y.mem j
  keep : ∀ i, i < p ∨ (p+r ≤ i ∧ i < p+r+k) ∨ p+r+2^w+2*n ≤ i → mem i = initial i

theorem returned {u : Data M 10} {t : Data M 11} {mem : ℕ → ℕ ⊕ K}
    (sep : p+r+2^w+2*n ≤ q) (len : k ≤ 2^w)
    (out : Journal.Result w p k n (memory (p+r) q k mem) y u) (h : Holds (p+r) q k u t) :
    Returned w p k n mem y t.mem := by
  have order : p+r+k ≤ q := by omega
  refine ⟨?_,?_,?_⟩
  · intro i
    have eq := (h.mem _).trans (out.slots i)
    rwa [before order (by omega)] at eq
  · intro i lo hi
    have eq := (h.mem _).trans (out.data i lo hi)
    rwa [gap (by omega) (by omega)] at eq
  intro i hi
  let a := atIndex (p+r) q k i
  have eq : atIndex (p+r) q k a = i := reverse order i
  have safe : u.mem a = memory (p+r) q k mem a := by
    by_cases hit : p+r ≤ a ∧ a < p+r+k
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hit.1
      rw [hj]
      exact out.restored _ (by omega)
    apply out.keep
    by_contra! bad
    by_cases low : a < p+r
    · rw [before order low] at eq
      omega
    rw [gap (by omega : p+r+k ≤ a) (by omega : a < q)] at eq
    omega
  have same := (h.mem a).trans safe
  simpa only [memory,Function.comp_apply,eq] using same

end RAMLib.Algebraic.Exchange
