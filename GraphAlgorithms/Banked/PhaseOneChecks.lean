import GraphAlgorithms.Banked.Smoothing
import GraphAlgorithms.Banked.SweepScore
import GraphAlgorithms.PathLoads
import GraphAlgorithms.Banked.Overlap
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Small exact instances. Vertices are numbered from zero. No floating-point
approximations or trusted evaluation of the real arithmetic are used here. -/
namespace RealRAM.PhaseOneChecks
open Matrix Finset
noncomputable section

open GraphAlgorithms.Electrical (path left)

theorem path_score : Cut.score path left = ⟨1,2,1/2⟩ := by
  have boundary : Cut.capacity path left = 1 := by
    rw [Cut.capacity, Fin.sum_univ_three, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    norm_num [path]
  rw [Cut.score, Cut.expansion, boundary, show Cut.balance left = 2 by decide]
  norm_num

/-- Any input memory with the indicated layout works, even with dirty
scratch cells. This specializes the running time as well as the output. -/
theorem path_evaluator :
    Hoare Cut.evaluate (fun s => path.Stored s ∧ Holds 1 (Cut.indicator left) s)
      (Cut.output ⟨1,2,1/2⟩) 142 := by
  rw [← path_score]
  exact Cut.evaluate_spec path left

theorem endpoint : Cut.expansion path {0} = 1 := by
  rw [Cut.expansion, show Cut.balance ({0} : Finset (Fin 4)) = 1 by decide,
    Cut.capacity, Fin.sum_univ_three, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
  norm_num [path]

/-- The loop contributes nothing, reversed parallel edges both contribute,
and a zero-capacity edge to the remaining vertex has no effect. -/
def parallel : Graph 3 4 :=
  ⟨![0,0,1,0], ![0,1,0,2], ![99,2,3,0], by intro i; fin_cases i <;> norm_num⟩

theorem parallel_score : Cut.expansion parallel {0} = 5 := by
  rw [Cut.expansion, show Cut.balance ({0} : Finset (Fin 3)) = 1 by decide,
    Cut.capacity, Fin.sum_univ_four, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  change ((0 + 2 + 3 + 0) / (↑(1 : ℕ) : ℝ)) = 5
  norm_num

theorem invalid_sides : ¬Cut.Valid (∅ : Finset (Fin 4)) ∧ ¬Cut.Valid (univ : Finset (Fin 4)) :=
  by simp [Cut.Valid]

def signal : Vec 4 := ![5,3,-3,-5]

theorem path_energy : path.energy signal = 44 ∧ dotProduct signal signal = 68 := by
  rw [Graph.energy_eq, Fin.sum_univ_three]
  constructor
  · change (1 : ℝ)*(5-3)^2 + 1*(3-(-3))^2 + 1*((-3)-(-5))^2 = 44
    norm_num
  · norm_num [signal, dotProduct, Fin.sum_univ_succ]

theorem path_sorted : Monotone (signal ∘ Fin.revPerm) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [signal, Fin.revPerm, Fin.rev, Fin.le_def] at *

theorem path_sweep : Sweep.Best path signal {2,3} ∧ Cut.expansion path {2,3} = 1/2 := by
  have split1 : Sweep.pref (Fin.revPerm : Sweep.Order 4) 1 = {3} := by decide
  have split2 : Sweep.pref (Fin.revPerm : Sweep.Order 4) 2 = {2,3} := by decide
  have split3 : Sweep.pref (Fin.revPerm : Sweep.Order 4) 3 = ({0} : Finset (Fin 4))ᶜ := by decide
  have right : ({2,3} : Finset (Fin 4)) = leftᶜ := by decide
  have mid : Cut.expansion path {2,3} = 1/2 := by
    rw [right, Cut.expansion_compl]
    exact congrArg Cut.Score.ratio path_score
  have last : Cut.expansion path {3} = 1 := by
    rw [Cut.expansion, show Cut.balance ({3} : Finset (Fin 4)) = 1 by decide,
      Cut.capacity, Fin.sum_univ_three, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    norm_num [path]
  refine ⟨?_, mid⟩
  have hgap : Sweep.Gap signal Fin.revPerm 2 :=
    ⟨1,2,rfl,rfl,by norm_num [signal, Fin.revPerm, Fin.rev]⟩
  rw [show ({2,3} : Finset (Fin 4)) = Sweep.side Fin.revPerm 2 by decide]
  apply Sweep.best_of_min path_sorted hgap
  intro k gap
  obtain ⟨lo,hi⟩ := gap.bounds
  interval_cases k <;> norm_num [split1, split2, split3, mid, last, endpoint]

/-- This form lets the RAM sweep choose either optimal side. -/
theorem path_best_value {S : Finset (Fin 4)} (h : Sweep.Best path signal S) :
    Cut.expansion path S = 1/2 := by
  have ⟨g, value⟩ := path_sweep
  exact (le_antisymm (h.2 _ g.1) (g.2 _ h.1)).trans value

private theorem signal_gap : ∃ i j, signal i < signal j :=
  ⟨3,0,by change (-5 : ℝ) < 5; norm_num⟩

theorem path_time : Sweep.time 4 3 = 2108 := by
  have lg : Nat.log 2 4 = 2 := by
    rw [Nat.log_of_one_lt_of_le (by decide) (by decide)]
    change Nat.log 2 2 + 1 = 2
    rw [Nat.log_of_one_lt_of_le (by decide) (by decide)]
    change Nat.log 2 1 + 1 + 1 = 2
    rw [Nat.log_one_right]
  norm_num [Sweep.time, Tournament.sortTime, Tournament.popTime, Sweep.scanTime, lg]

/-- The RAM must sort the scores and construct both rank arrays itself. -/
theorem path_sweep_ram :
    Hoare Sweep.program (fun s => path.Stored s ∧ Holds 1 signal s)
      (fun t => ∃ S, Holds 4 (Cut.indicator S) t ∧ Cut.expansion path S = 1/2)
      2108 := by
  rw [← path_time]
  apply (Sweep.program_spec path signal signal_gap).post
  rintro t ⟨_,S,b,_,out⟩
  exact ⟨S,out,path_best_value b⟩

/-- The indicator survives scoring. The extra 169 steps cover a four-entry
copy and the complete cut evaluator. -/
theorem path_scored :
    Hoare Sweep.scored (fun s => path.Stored s ∧ Holds 1 signal s)
      (fun t => (∃ S, Sweep.Best path signal S ∧ Holds 1 (Cut.indicator S) t) ∧
        t.scalar 4 0 = 1/2) 2277 := by
  have h := Sweep.scored_spec path signal signal_gap
  rw [Sweep.scoredTime, path_time] at h
  apply h.post
  rintro t ⟨_,S,b,_,out,score⟩
  exact ⟨⟨S,b,out⟩,score.2.2.trans (path_best_value b)⟩

/-- A strict threshold cannot choose one vertex out of a tied pair. -/
theorem no_split_tie : ¬Sweep.Candidate (![0,0,1,1] : Vec 4) {0} := by
  rintro ⟨_,_,h|h⟩
  · have bad := h 0 (by decide) 1 (by decide)
    norm_num at bad
  · have bad := h 1 (by decide) 0 (by decide)
    norm_num at bad

def edge : Graph 2 1 := ⟨![0], ![1], ![1], fun i => by fin_cases i; norm_num⟩

theorem step_bound : GraphAlgorithms.Smoothing.bound edge = 3 := by
  have deg : ∀ i, edge.degree i = 1 := by
    intro i; fin_cases i <;> norm_num [Graph.degree, Graph.gather, edge, Fin.sum_univ_one]
  have peak : IsGreatest (Set.range edge.degree) 1 := by
    refine ⟨⟨0, deg _⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (deg i).le
  rw [GraphAlgorithms.Smoothing.bound, GraphAlgorithms.Smoothing.maxDegree, peak.csSup_eq]
  norm_num

/-- The antisymmetric mode on a unit edge reaches the optimizer in one
step when the algorithm computes its own step size. -/
theorem one_step :
    GraphAlgorithms.Smoothing.iterate edge ![1,-1] (GraphAlgorithms.Smoothing.bound edge) 1 = ![1/3,-1/3] ∧
    ∀ z, GraphAlgorithms.Smoothing.objective edge ![1,-1] ![1/3,-1/3] ≤ GraphAlgorithms.Smoothing.objective edge ![1,-1] z := by
  constructor
  · rw [step_bound, GraphAlgorithms.Smoothing.iterate, GraphAlgorithms.Smoothing.iterate, GraphAlgorithms.Smoothing.step, mulVec_zero]
    ext i; fin_cases i <;> norm_num
  · rw [GraphAlgorithms.Smoothing.minimizer_iff, add_mulVec, one_mulVec, Graph.lap_apply, Graph.transpose_apply]
    ext i; fin_cases i <;> norm_num [Graph.gather, Graph.flux, edge, Fin.sum_univ_one]

theorem one_step_ram :
    Hoare Smoothing.program (fun s => edge.Stored s ∧ Holds 1 ![1,-1] s ∧ s.nat 0 2 = 1)
      (Holds 2 ![1/3,-1/3]) 200 := by
  have h := Smoothing.program_spec edge ![1,-1] 1
  rw [one_step.1, Smoothing.time_eq] at h
  exact h.post fun _ ht => ht.2.2.1

/-- No read of a nonexistent maximum degree is needed for empty input. -/
theorem empty_setup (G : Graph 0 0) :
    Hoare Smoothing.program (fun s => G.Stored s ∧ Holds 1 (0 : Vec 0) s ∧ s.nat 0 2 = 0)
      (fun t => t.scalar 4 0 = 1) 38 := by
  have h := Smoothing.program_spec G 0 0
  rw [Smoothing.time_eq] at h
  apply h.post
  intro t ht
  simpa [GraphAlgorithms.Smoothing.bound, GraphAlgorithms.Smoothing.maxDegree] using ht.2.2.2

end
end RealRAM.PhaseOneChecks
