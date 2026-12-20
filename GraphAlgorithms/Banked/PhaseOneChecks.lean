import GraphAlgorithms.CutChecks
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

open GraphAlgorithms.Cut.Checks (path_score endpoint signal)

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

end
end RealRAM.PhaseOneChecks
