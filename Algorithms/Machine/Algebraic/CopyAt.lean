module
public import Algorithms.Machine.Algebraic.Transfer

/-! A fixed-address copy with no register preconditions. Only the
destination range changes, including when copying from higher addresses. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {n p q w : ℕ} {s : Data (model K less) 7} {z : Fin n → ℕ ⊕ K}

def copySlots : Tabulate 7 := ⟨3,2,1,4,5,6,by decide,by decide⟩

def copyAt (q p n : ℕ) : Code (model K less) 7 :=
  .seq (.op (.const 0 (.word q))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word n))) <| .seq (.op (.const 4 (.word p))) (copySlots.copy 0)

theorem copyAt_spec (one : 1 < 2^w) (hp : p+n < 2^w) (hq : q+n < 2^w)
    (safe : q+n ≤ p ∨ p ≤ q) (cells : ∀ j : Fin n, s.mem (q+j.val) = z j)
    (valid : ∀ j, admissible w (z j) = true) :
    ∃ t, Exec w (copyAt q p n) s t (7*n+7) ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧
      ∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a := by
  let d := (((s.set 0 (.inl q)).set 1 (.inl 1)).set 2 (.inl n)).set 4 (.inl p)
  obtain ⟨t,run,_,out,_,rest⟩ := copySlots.copy_spec (s := d) (src := 0)
    (fun i => i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by omega : n < 2^w) hp.le hq.le safe cells valid
  rw [show 7*n+7 = 1+(1+(1+(1+(1+(n*7+2))))) by omega]
  exact ⟨t,(exec_word (by omega : q < 2^w)).seq <| (exec_word one).seq <|
    (exec_word (by omega : n < 2^w)).seq <| (exec_word (by omega : p < 2^w)).seq run,out,rest⟩

end RAMLib.Algebraic
