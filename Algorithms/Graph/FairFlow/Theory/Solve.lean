import Algorithms.Graph.FairFlow.Theory.Stage

/-! A fair cut and its actual witnessing flow, given a congestion
approximator on the same graph. This is a variant of the LNPS
deficit method. No auxiliary induced-graph approximator is invoked. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] [DecidableEq E] (G : Network V E) (C : I → Finset V)
  (s t : V) (T L N : ℕ) (δ : ℝ)

/-- When the gap has fallen to the prescribed tolerance, a final
probe with this budget must return an approximate circulation. -/
def fairSolve : Finset V × (E → ℝ) :=
  if (∑ i, G.cap i) ≤ 0 then ({s},0) else
    let S := G.refineCut C s t T δ N
    let res := G.probe C s t S (target δ N) (G.allowance N) (le_max_left _ _) T
    let f := res.elim (fun _ => 0) id
    let j := G.repairFlow C T L (G.imbalance s t S f) (δ/3)
    (S,corrected f j δ)

variable {G C s t T L N δ} {K a : ℝ}

omit [Fintype V] [DecidableEq E] in
theorem empty_fair (ne : s ≠ t) (z : (∑ i, G.cap i) ≤ 0) :
    G.Fair s t a {s} 0 := by
  have zero (i : E) := le_antisymm
    ((single_le_sum (fun j _ => G.nonneg j) (mem_univ i)).trans z) (G.nonneg i)
  exact ⟨⟨mem_singleton_self _,by simpa using ne.symm⟩,fun i => by simp [zero i],
    ⟨0,by ext; simp [net,pair]⟩,fun i => by simp [zero i]⟩

theorem Controls.solve (h : G.Controls C K) (ne : s ≠ t) (ht : 0 < T) (wide : 4*K ≤ T)
    (ratio : G.Ratio L) (hd : 0 < δ) (acc : 2*(1/(T:ℝ))*K ≤ δ/3)
    (ha : 0 < a) (room : 1/a + δ ≤ 1-2*δ*(N+1:ℝ))
    (tiny : ∀ i, G.allowance N ≤ δ*G.cap i) :
    let (S,f) := G.fairSolve C s t T L N δ
    G.Fair s t a S f := by
  unfold fairSolve
  by_cases z : (∑ i, G.cap i) ≤ 0
  · rw [ite_eq_left z]
    exact empty_fair ne z
  rw [ite_eq_right z]
  have vol := not_le.mp z
  have pos : 0 < 1/a := by positivity
  have bound : 2*δ*N ≤ 1 := by linarith
  obtain ⟨m,gap⟩ := h.refine_spec ne vol ht hd.le (by linarith : 2*(1/(T:ℝ))*K ≤ δ) bound
  let S := G.refineCut C s t T δ N
  let r := target δ N
  let D := G.allowance N
  have hr : 0 ≤ r := le_max_left _ _
  have le : r ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have frac : 1/a+δ ≤ r-2*δ := by
    have ge : 1-2*δ*N ≤ r := le_max_right _ _
    linarith
  have p := probe_spec m le hr (by unfold D allowance; positivity : 0 < D) ht
  let res := G.probe C s t S r D hr T
  change let f := res.elim (fun _ => (0 : E → ℝ)) id
         G.Fair s t a S (corrected f (G.repairFlow C T L (G.imbalance s t S f) (δ/3)) δ)
  generalize eq : res = ans
  unfold res S at eq
  rw [eq] at p
  rcases ans with Z|f
  · have gain : (G.discount S r hr).cut Z < r*G.cut S-D := p.2
    have bad : r*G.cut S ≤ D+(G.discount S r hr).cut Z := gap Z p.1
    linarith
  have wf : G.Within S r D hr f := p.1
  have small : G.Small C (G.imbalance s t S f) (2*(1/T)) := p.2
  have ok := h.route (G.imbalance_sum s t S f) small (by positivity)
  obtain ⟨net,bd⟩ := h.repair ht wide ratio (by positivity : 0 < δ/3) (ok.relax acc)
  rw [show 3*(δ/3) = δ by ring] at bd
  exact wf.finish le m.1 net bd hd.le ha frac tiny

end GraphAlgorithms.Congestion.Network
