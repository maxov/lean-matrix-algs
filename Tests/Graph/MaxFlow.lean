import Algorithms.Graph.MaxFlow.Accelerated.Complexity

/-! The exit guarantees in the original edge order, including the case
of no positive-capacity path and an unused zero-capacity edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.MaxFlowTests
open Network Network.MaxFlow RAMLib RAMLib.Online RAMLib.Online.Flat

private def parallel : Network (Fin 2) (Fin 4) where
  src := ![0,1,0,0]
  dst := ![1,0,1,0]
  cap := ![1/4,1/2,0,2]
  nonneg i := by fin_cases i <;> norm_num

private def success (y : Exit 88) :=
  ∃ (p : ℕ) (S : Finset (Fin 2)) (f : Fin 4 → ℝ),
    y.1 = .inl p ∧ Cslib.GenericRAM.OutputsSlice y.2.mem p (report S f) ∧
    2/3 ≤ parallel.sent S f ∧ parallel.sent S f ≤ 3/4 ∧ f 2 = 0

-- Reversal changes the sign of the second flow. Both capacities count
-- towards the value. Neither the zero edge nor the loop increases it.
example :
    (execution parallel 0 1 (1/8)).expectReal
      (fun a => a.result.elim 1 (fun y => Random.miss (success y))) ≤ 1/2^parallel.autoBits := by
  apply meets (by decide) (by norm_num) (by norm_num)
  rintro y ⟨p,S,f,ptr,stored,h,ans,cut⟩
  have exactCut : parallel.cut S = 3/4 := by
    norm_num [Network.cut,cross,parallel,Fin.sum_univ_succ,h.sep.1,h.sep.2]
  have upper := value_le_cut h.sep (show parallel.Routes (pair 0 1 (parallel.sent S f)) 1 from
    ⟨f,ans.2.2.1,ans.2.1⟩)
  refine ⟨p,S,f,ptr,stored,by linarith,upper.trans_eq exactCut,?_⟩
  simpa [parallel] using h.feasible 2

private def empty : Network (Fin 2) (Fin 0) where
  src := Fin.elim0
  dst := Fin.elim0
  cap := Fin.elim0
  nonneg i := Fin.elim0 i

example : Contract empty 0 1 1 :=
  verified (by decide) (by norm_num) (by norm_num)

example (y : Exit 88) (h : Result empty 0 1 1 y) :
    ∃ S f, empty.ApproxMax 0 1 1 0 f ∧ empty.Fair 0 1 (1+1) S f := by
  obtain ⟨_,S,f,_,_,fair,ans,_⟩ := h
  have zero : empty.sent S f = 0 := by simp [sent]
  rw [zero] at ans
  exact ⟨S,f,ans,fair⟩

-- Inverse accuracy doubles at the same cost in refinements as a
-- one-bit increase in the capacity-ratio parameter.
example : MaxFlow.stages 8 1024 = 132 ∧ MaxFlow.stages 8 2048 = 138 := by decide

-- One instruction list handles graphs with different edge counts. Its
-- word width for the second graph is independent of arbitrary accuracy.
example : ∃ (r : ℕ) (code : Flat.Program r),
    (∃ w T, Fixed.Correct code w T empty 0 1 1) ∧
    ∃ w, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ T, Fixed.Correct code w T parallel 1 0 ε := by
  obtain ⟨r,code,D,i,ok⟩ := Fixed.verified
  refine ⟨r,code,⟨_,_,(ok empty 0 1 1 (by decide) (by norm_num) le_rfl).1⟩,
    D*((Fintype.card (Fin 2)+Fintype.card (Fin 4)+2^parallel.autoBits).log2+1),?_⟩
  intro ε pos hi
  exact ⟨_,(ok parallel 1 0 ε (by decide) pos hi).1⟩

-- An optimality certificate can leave a crossing edge entirely unused.
-- Here the second parallel edge carries one half in the reverse direction.
example :
    let f : Fin 4 → ℝ := ![0,-1/2,0,0]
    MaxFlow.BoxSimplex.valid parallel 0 1 (1/2) {0} f = true ∧
      parallel.accepts 0 1 (1+1/2) {0} f = false := by
  intro f
  constructor
  · rw [MaxFlow.BoxSimplex.valid,decide_eq_true_eq,
      scoreWith_zero _ _ _ _ _ (by unfold MaxFlow.BoxSimplex.penalty; exact le_max_right ..)]
    refine ⟨by simp [Separates],fun i => ?_,?_,?_⟩
    · fin_cases i <;> norm_num [parallel,f]
    · ext i
      fin_cases i <;> norm_num [Network.net,column,sent,cross,pair,parallel,f,Fin.sum_univ_succ]
    norm_num [MaxFlow.BoxSimplex.penalty,Network.cut,cross,sent,parallel,f,Fin.sum_univ_succ]
  rw [Bool.eq_false_iff]
  intro eq
  have bad := ((parallel.accepts_iff ..).mp eq).across 0
  norm_num [parallel,cross,f] at bad

example : ∃ (r : ℕ) (code : Flat.Program r),
    (∃ w T, MaxFlow.BoxSimplex.Accelerated.Correct code w T empty 0 1 1) ∧
    ∃ w, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T, MaxFlow.BoxSimplex.Accelerated.Correct code w T parallel 1 0 ε := by
  obtain ⟨r,code,D,i,ok⟩ := MaxFlow.BoxSimplex.Accelerated.near_linear
  obtain ⟨w,_,forEmpty⟩ := ok empty
  obtain ⟨t,h,_⟩ := forEmpty 0 1 1 (by decide) (by norm_num) le_rfl
  obtain ⟨w',_,forParallel⟩ := ok parallel
  refine ⟨_,code,⟨_,_,h⟩,w',?_⟩
  intro ε pos hi
  obtain ⟨t',h',_⟩ := forParallel 1 0 ε (by decide) pos hi
  exact ⟨_,h'⟩

end GraphAlgorithms.Congestion.MaxFlowTests
