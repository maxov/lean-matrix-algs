import Algorithms.Discrepancy.Progress.Theory.Costs
import Algorithms.Machine.Rational.Transfer
import Algorithms.Machine.Algebraic.Order
import Algorithms.Machine.Algebraic.Scan
import Algorithms.Machine.Memory.Scratch

/-! Ordered potential comparisons. Each level contains the tagged
candidate potentials in generator order. The result gives the first
successful level and one-based position, or the next level and zero.
No pass bit, decrease threshold or stopping position is an input. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p : ℕ} {v x : ℚ}

abbrev Trial := Bool × ℚ
abbrev Level := List Trial
abbrev Request := ℕ × ℚ × List Level

def decrease (B k : ℕ) : ℚ := (1 / 2^k)^2 / (500 * B)

theorem decrease_next (B k : ℕ) : decrease B (k+1) = decrease B k / 4 := by
  unfold decrease
  rw [pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def passes (B k : ℕ) (v : ℚ) (x : Trial) : Bool :=
  decide ((if x.1 then 1 else decrease B k) ≤ v - x.2)

def used (f : Trial → Bool) : Level → ℕ
  | [] => 0
  | a :: as => if f a then 1 else used f as+1

theorem used_le (f : Trial → Bool) (l : Level) : used f l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => simp only [used,List.length_cons]; split <;> omega

theorem used_all {f : Trial → Bool} {l : Level} (h : l.find? f = none) :
    used f l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons] at h
    split at h
    · contradiction
    · rename_i g
      simp [used,g,ih h]

structure Report where
  answer : ℕ × ℕ
  levels : ℕ
  tests : ℕ
  deriving DecidableEq, Repr

def scan (B : ℕ) (v : ℚ) : ℕ → List Level → Report
  | k, [] => ⟨(k,0),0,0⟩
  | k, l :: ls =>
    let f := passes B k v
    if (l.find? f).isSome then ⟨(k,used f l),1,used f l⟩
    else
      let r := scan B v (k+1) ls
      ⟨r.answer,r.levels+1,used f l+r.tests⟩

abbrev Q := ordered ℚ
abbrev X := Data Q 16
abbrev Prog := Code Q 16

abbrev trial : ValueEncoding Q Trial := encProd encBool encField
abbrev level : ValueEncoding Q Level := encList trial
abbrev input : ValueEncoding Q Request := encProd encWord (encProd encField (encList level))
abbrev output : ValueEncoding Q (ℕ × ℕ) := encProd encWord encWord

def cells (l : Level) := l.flatMap trial.encode
def rows (ls : List Level) := ls.flatMap level.encode

theorem cons (b : Bool) (x : ℚ) (l : Level) :
    cells ((b,x)::l) = .inl b.toNat :: .inr x :: cells l := rfl

theorem cells_length (l : Level) : (cells l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,List.length_cons,List.length_cons,ih,List.length_cons]; omega

theorem row (l : Level) (ls : List Level) :
    rows (l::ls) = .inl l.length :: (cells l ++ rows ls) := rfl

theorem length_le (ls : List Level) : ls.length ≤ (rows ls).length := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih => rw [row,List.length_cons,List.length_cons,List.length_append]; omega

theorem budget_le (B k : ℕ) (v : ℚ) (ls : List Level) :
    let r := scan B v k ls
    r.levels+r.tests ≤ (rows ls).length := by
  induction ls generalizing k with
  | nil => exact le_rfl
  | cons l ls ih =>
    specialize ih (k+1)
    have := used_le (passes B k v) l
    have := cells_length l
    simp only [scan,row,List.length_cons,List.length_append]
    split <;> dsimp only <;> omega

end
end MatrixDiscrepancy.StepCount.Halving
