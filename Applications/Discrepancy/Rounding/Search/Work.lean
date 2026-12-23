import Applications.Discrepancy.Rounding.Search.Trajectory

import Applications.Discrepancy.Direction.Run

/-! Lift the actual accepted and rejected potentials on the trajectory.
This is an accounting theorem for calls on their explicit operands.
It does not charge a candidate generator with unit cost. -/
namespace MatrixDiscrepancy.Algorithm.Input
open StepCount StepCount.Halving
noncomputable section

variable {n d r : ℕ} (a : Input n d r)

def active (x : a.Space) := Fintype.card x.I

theorem potentials (pick : a.Choose) :
    ∃ q : a.Space → ℚ, ∀ y, Visited (a.searcher pick) (limit n d) a.initial y →
      ExactAt (a.searcher pick) q y := by
  classical
  let q (y : a.Space) : ℚ := if h : RQ y.pot then h.choose else 0
  have eq (y : a.Space) (h : RQ y.pot) : (q y : ℝ) = y.pot := by
    unfold q; rw [dite_eq_left h]; exact h.choose_spec
  refine ⟨q,fun y hy => ?_⟩
  have g := a.visited_rational pick hy
  exact ⟨eq _ g.potential,fun _ t ht =>
    eq _ (g.candidate (parameters n d r) pick (t := t) ht).potential⟩

def searchTime (B : ℕ) :=
  29*(2000*B^66+1)+41*(2000*B^66*(32*Nat.clog 2 B))

theorem search_calls (pick : a.Choose) {extra : a.Space → ℕ → Prop} {P : ℕ}
    (aux : ∀ x, Visited (a.searcher pick) (limit n d) a.initial x → x.done = false →
      ∃ t, extra x t ∧ t ≤ P) :
    let b := limit n d
    let m := a.searcher pick
    let u := counts m b (2000*b^66) a.initial
    ∃ (y : a.Space) (q : a.Space → ℚ), a.solveWith pick = some y.output ∧ Goal r a.A a.z y.output ∧
      charge u ≤ searchTime b ∧
      ∀ w, Width b w → ∃ t, Calls m b q a.active extra w a.initial y t ∧
        t ≤ charge u+2000*b^66*P := by
  obtain ⟨j,y,hr,hs,hj,_,hg,_⟩ := a.trajectory pick
  obtain ⟨q,data⟩ := a.potentials pick
  have count : ∀ x k, ((a.searcher pick).trials x k).length ≤ 2 :=
    fun x => x.count (parameters n d r) pick
  refine ⟨y,q,hs,hg,(charge_bound count hr).trans ?_,fun w hw =>
    ?_⟩
  · unfold searchTime
    have le := (Nat.sub_le (depth (limit n d)) 1).trans (depth_le _)
    gcongr
  · have check (x : a.Space) : a.active x ≤ limit n d ∧
        (a.searcher pick).done x = decide (a.active x = 0) := by
      have := x.size
      exact ⟨by unfold active; omega,rfl⟩
    obtain ⟨t,run,le⟩ := path (certified (parameters n d r) pick) hw check count data aux .start hr
    exact ⟨_,run,le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)⟩


end
end MatrixDiscrepancy.Algorithm.Input
