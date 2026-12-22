import Algorithms.Graph.Congestion.Theory.Schedule

/-! The black-box step of LRW §6. The solver hypothesis is explicit.
The construction schedule is bounded for every tape. Correctness and
the applicability of the solver's price are joint high-probability events. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

structure FlowResult (E : Type) where
  value : ℝ
  flow : E → ℝ
  work : ℕ

/-- External solver interface in §6. The factor C includes any
logarithmic overhead. A solver must return an actual feasible flow. -/
def Solver (s t : V) (ε C : ℝ) (solve : List (V → V) → ℝ → FlowResult E) :=
  ∀ ps K, 1 ≤ K → G.Approximates ps K →
    let ans := solve ps K
    G.ApproxMax s t ε ans.value ans.flow ∧
      ε*ans.work ≤ C*K*(memberships univ ps + (Fintype.card E : ℝ))

/-- The specifications are satisfiable for the value and flow fields
by residual correction. This statement assigns no price to finding them. -/
theorem finish_flow {s t : V} {ε K : ℝ} (ne : s ≠ t) (he : 0 < ε) (le : ε ≤ 1)
    (hk : 1 ≤ K) {ps : List (V → V)} (h : G.Approximates ps K) :
    ∃ q f, G.ApproxMax s t ε q f := by
  have p : 0 < K := by linarith
  obtain ⟨q,f,S,w⟩ := G.residual_exists ps p ne he
  obtain ⟨j,a,_⟩ := w.finish h p he le
  exact ⟨_,j,a⟩

variable {G} {b : ℕ} {s t : V} {ε C : ℝ} {solve : List (V → V) → ℝ → FlowResult E}

variable [FairRoutine V E]

theorem Input.maximum_flow (g : G.Input b) (hc : 0 ≤ C) (he : 0 < ε)
    (solver : G.Solver s t ε C solve) (fair localPrice : ℕ) :
    let k := confidence b b
    let setup := constructionBudget b k fair localPrice (Fintype.card V) (Fintype.card E)
    risk (fun a : Tape V b k =>
      let result := G.generate b k a
      let ans := solve (levels id result.1) (qualityBound b k)
      let bill := (result.2.map (G.visitBudget b k fair localPrice)).sum + ans.work
      G.ApproxMax s t ε ans.value ans.flow ∧
      ε*bill ≤ ε*setup + C*(2^56*(b:ℝ)^7)*((b+1:ℝ)*Fintype.card V + Fintype.card E)) ≤
      1/2^b := by
  let k := confidence b b
  obtain ⟨lo,hi⟩ := quality_bound g.pos
  apply le_trans _ g.approximator
  apply risk_mono
  intro a ok
  let result := G.generate b k a
  let ps := levels id result.1
  have h : G.Approximates ps (qualityBound b k) := ok.2.2.1
  obtain ⟨correct,work⟩ := solver ps _ lo h
  have size : memberships univ ps = (b+1) * Fintype.card V := ok.2.1
  dsimp only at work ⊢
  rw [size] at work
  push_cast at work
  refine ⟨correct,?_⟩
  rw [Nat.cast_add,mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (G.all_tapes_budget b k a fair localPrice)) he.le)
  exact work.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hc) (by positivity))

end GraphAlgorithms.Congestion.Network
