import Applications.Discrepancy.Rounding.Motion.Power

/-! Locate the first active coordinate strictly within a step of
the boundary. The length and zero sign indicate exhaustion. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

def sign (x : ℚ) : ℚ := if 0 ≤ x then 1 else -1

def find (k : ℕ) : List ℚ → ℕ × ℚ
  | [] => (0,0)
  | x :: l => if 1 < |x|+dt k then (0,sign x) else
      let z := find k l
      (z.1+1,z.2)

theorem earliest (atIdx : l[i]? = some x) (hit : 1 < |x|+dt k)
    (before : ∀ j y, j < i → l[j]? = some y → |y|+dt k ≤ 1) :
    find k l = (i,sign x) := by
  induction l generalizing i with
  | nil => simp at atIdx
  | cons a l ih =>
    cases i with
    | zero =>
      simp at atIdx
      subst x
      rw [find,ite_eq_left hit]
    | succ i =>
      have skip := before 0 a (by omega) rfl
      rw [List.getElem?_cons_succ] at atIdx
      have later := ih atIdx (fun j y hj hy => before (j+1) y (by omega) hy)
      rw [find,ite_eq_right (not_lt.mpr skip),later]

theorem absent (h : ∀ x ∈ l, |x|+dt k ≤ 1) : find k l = (l.length,0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [find,ite_eq_right (not_lt.mpr (h x List.mem_cons_self)),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons]

structure Ready (s : X) (k n i : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  src : s.regs 1 = .inl 2
  len : s.regs 2 = .inl n
  idx : s.regs 3 = .inl i
  val : s.regs 4 = .inr 0
  one : s.regs 8 = .inl 1
  step : s.regs 17 = .inr (dt k)
  unit : s.regs 20 = .inr 1
  nil : s.regs 21 = .inr 0
  neg : s.regs 22 = .inr (-1)

end
end MatrixDiscrepancy.Algorithm.Near
