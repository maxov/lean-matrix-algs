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
  refine Nat.add_le_add_left ?_ _
  refine (List.sum_le_length_nsmul _ (levelPrice b (depth b) b) ?_).trans ?_
  · intro price mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have hk' : k ≤ depth b := by
      obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hk
      omega
    unfold levelPrice motionTime
    gcongr
  · rw [List.length_map,List.length_range',smul_eq_mul]

def LevelRuns (y : a.Space) (v : y.Branch) (k : ℕ) : Prop :=
  Freezes y k ∧
  ∀ i, Moves (limit n d) k (y.x i) (y.r i) (v.h i) (v.u i) ∧
    Moves (limit n d) k (y.x i) (y.r i) (-v.h i) (-v.u i)

def Prepared (y : a.Space) (price : ℕ) : Prop :=
  price = extraPrice (limit n d) (Fintype.card y.I) ∧
  ∃ v, y.Projected (degree n d r) v ∧ y.RunsDirection v ∧
    ∀ k ∈ List.range' 2 (depth (limit n d)-1), a.LevelRuns y v k

attribute [local irreducible] Freezes Moves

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
