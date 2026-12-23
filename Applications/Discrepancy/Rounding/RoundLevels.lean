import Applications.Discrepancy.Rounding.Search.Work

import Applications.Discrepancy.Rounding.Freeze.Trial
import Applications.Discrepancy.Rounding.Motion.Trial

/-! Generate both rounded orientations at each level, as well as the
first eligible freeze. Budget the entire schedule, including levels
which will be skipped. One direction suffices for all exponents. -/
namespace MatrixDiscrepancy.Algorithm.Input
open StepCount StepCount.Halving
noncomputable section

variable {n d r k b m : ℕ} (a : Input n d r)

def levelPrice (b k m : ℕ) := 22+4*k+13*m+m*(motionTime k b+motionTime k b)

def extraPrice (b m : ℕ) :=
  scanBudget b+((List.range' 2 (depth b-1)).map (fun k => levelPrice b k m)).sum

def extraBound (b : ℕ) := scanBudget b+(depth b-1)*levelPrice b (depth b) b

theorem extra_le (le : m ≤ b) : extraPrice b m ≤ extraBound b := by
  have bound (l : List ℕ) (h : ∀ k ∈ l, k ≤ depth b) :
      (l.map (fun k => levelPrice b k m)).sum ≤ l.length*levelPrice b (depth b) b := by
    induction l with
    | nil => simp
    | cons k l ih =>
      have hk := h k List.mem_cons_self
      have rest := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      refine Nat.add_le_add rest ?_
      unfold levelPrice motionTime
      gcongr
  have on (k) (hk : k ∈ List.range' 2 (depth b-1)) : k ≤ depth b := by
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hk
    omega
  have cost := bound _ on
  rw [List.length_range'] at cost
  exact Nat.add_le_add_left cost _

open Cslib.GenericRAM in
def LevelRuns (y : a.Space) (v : y.Branch) (k : ℕ) : Prop :=
  (∃ x : Fin (Fintype.card y.I) → ℚ, (∀ i, (x i:ℝ) = y.x (y.enum i)) ∧
    ∀ w, Cslib.WordRAM.logWidth 7 (k+2+Fintype.card y.I) ≤ w →
      ∃ t, ExecutesSlice w (Near.program.program 0)
        (.initList (.inl 0) (Near.input.encode (k,List.ofFn x)))
        (Near.output.encode (freezeAt y k)) t ∧ t ≤ 22+4*k+13*Fintype.card y.I) ∧
  ∀ i, Moves (limit n d) k (y.x i) (y.r i) (v.h i) (v.u i) ∧
    Moves (limit n d) k (y.x i) (y.r i) (-v.h i) (-v.u i)

def Prepared (y : a.Space) (price : ℕ) : Prop :=
  price = extraPrice (limit n d) (Fintype.card y.I) ∧
  ∃ v, y.Projected (degree n d r) v ∧ y.RunsDirection v ∧
    ∀ k ∈ List.range' 2 (depth (limit n d)-1), a.LevelRuns y v k

theorem prepare (y : a.Space) (hy : Visited (a.searcher a.pickColumn) (limit n d) a.initial y)
    (hd : y.done = false) :
    ∃ t, a.Prepared y t ∧ t ≤ extraBound (limit n d) := by
  have hv : y.pot ≤ (limit n d : ℝ) :=
    (a.initial_rational.visited (parameters n d r) a.pickColumn a.start_le hy).1
  have scan := a.directions hy hv hd
  have := y.size
  refine ⟨_,⟨rfl,_,scan,scan.call y,fun k _ => ?_⟩,extra_le (by omega)⟩
  exact ⟨a.freeze_call a.pickColumn hy k,fun i => a.move_calls hy hv hd k i⟩

end
end MatrixDiscrepancy.Algorithm.Input
