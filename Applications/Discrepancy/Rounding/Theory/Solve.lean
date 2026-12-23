import Applications.Discrepancy.Rounding.Theory.Start

/-!
# The rounded search from Gaussian-rational inputs to signs

The statement counts stopping checks, visited scales, listed candidates
and tests on the two orientations.
-/
namespace MatrixDiscrepancy.Algorithm.Input
open Matrix StepCount
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n d r : ℕ} (a : Input n d r)

abbrev Choose := Selector (Fin d ⊕ Fin d) (Goal r a.A a.z) (power r d) (limit n d)
def defaultChoice : a.Choose := select (parameters n d r)
def searcher (pick : a.Choose) : Machine a.Space := machine (parameters n d r) pick
def solveWith (pick : a.Choose) : Option (Fin n → ℝ) :=
  (run (a.searcher pick) (limit n d) (2000 * (limit n d)^66) a.initial).map
    fun result => result.2.output
def solve : Option (Fin n → ℝ) := a.solveWith a.defaultChoice

/-- The return value and the work counts refer to the very same run. -/
theorem trajectory (pick : a.Choose) :
    let b := limit n d
    let report := counts (a.searcher pick) b (2000 * b^66) a.initial
    ∃ j y, run (a.searcher pick) b (2000 * b^66) a.initial = some (j,y) ∧ a.solveWith pick = some y.output ∧
      j ≤ 2000 * b^66 ∧ y.done = true ∧ Goal r a.A a.z y.output ∧
      report.checks = j + 1 ∧ report.scales ≤ j * (depth b - 1) ∧
      report.tested ≤ report.listed ∧ report.listed ≤ report.scales * 2 := by
  let q := parameters n d r
  obtain ⟨j,y,hr,hj,hd,_⟩ := analytic_terminates (certified q pick) a.start_le
  refine ⟨j,y,hr,?_,hj,hd,y.terminal hd,counts_bound _ _ _ (fun z => z.count q pick) hr⟩
  simp only [solveWith, searcher, hr, Option.map_some]

theorem solve_correct :
    ∃ s, a.solve = some s ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, (s i - (a.z i:ℝ)) • a.A i‖ ≤
        32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) * Real.sqrt ‖∑ i, a.A i ^ 2‖ := by
  obtain ⟨_,y,_,h,_,_,hg,_⟩ := a.trajectory a.defaultChoice
  exact ⟨y.output,h,hg⟩

end
end MatrixDiscrepancy.Algorithm.Input
