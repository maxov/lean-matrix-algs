import Algorithms.Graph.MaxFlow.Theory.BoxSimplex

/-! Recover either a cheaper separating cut or a conservatively scaled
feasible flow from one approximate saddle point. The exact correction
uses a fixed-tolerance game and tree routing independently of ε. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    {G : Network V E} {C : I → Finset V} {s t : V} {q ε η K : ℝ}
    {x : E → ℝ} {y : I × Bool → ℝ}

omit [Fintype V] [Fintype I] in
theorem residual (hq : 0 ≤ q) (small : η < 1) (hx : Box x)
    (scores : ∀ j, score G C s t q x j ≤ η) :
    G.Small C (G.net (flow G x) - pair s t q) (2*η) := by
  intro i
  have a := scores (i,true)
  have b := scores (i,false)
  simp only [score,signOf,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,
    Pi.sub_apply,sum_sub_distrib] at a b
  simp only [Pi.sub_apply,sum_sub_distrib,abs_sub_comm (∑ v ∈ C i, G.net (flow G x) v)]
  rcases (G.cut_nonneg (C i)).eq_or_lt with z|pos
  · have bound := (flow_bounded (G := G) hx).cut_le (C i)
    rw [← z,mul_zero] at bound
    have zero := abs_nonpos_iff.mp bound
    rw [zero,pair_sum,← z,mul_zero]
    rcases hq.eq_or_lt with h|h
    · simp [← h]
    rw [scale,ite_eq_left z.symm,div_le_iff₀ h,zero,pair_sum] at a b
    have tight := mul_lt_of_lt_one_left h small
    split_ifs at a b ⊢ <;> simp <;> linarith
  rw [scale,ite_eq_right pos.ne',div_le_iff₀ (by positivity)] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A candidate lower endpoint. Only the last accepted flow needs
an actual routing of its residual. -/
def Candidate (G : Network V E) (s t : V) (q ε : ℝ) (f : E → ℝ) :=
  G.Bounded f 1 ∧ G.Routes (G.net f - pair s t q) (ε/3)

omit [Fintype I] in
theorem candidate (ctrl : G.Controls C K) (hk : 1 ≤ K) (hq : 0 ≤ q)
    (pos : 0 < ε) (hi : ε ≤ 1) (box : Box x)
    (scores : ∀ j, score G C s t q x j ≤ ε/(6*K)) :
    Candidate G s t q ε (flow G x) := by
  have kp : 0 < K := zero_lt_one.trans_le hk
  have small : ε/(6*K) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have pass := residual hq small box scores
  have bal : ∑ v, (G.net (flow G x) - pair s t q) v = 0 := by
    simp [sum_sub_distrib,pair_sum]
  have routable := ctrl.route bal pass (by positivity)
  rw [show 2*(ε/(6*K))*K = ε/3 by field_simp; ring] at routable
  exact ⟨flow_bounded box,routable⟩

variable [DecidableEq E] {T L : ℕ}

def finish (G : Network V E) (C : I → Finset V) (s t : V) (q ε : ℝ)
    (T L : ℕ) (f : E → ℝ) :=
  corrected f (G.repairFlow C T L (G.net f - pair s t q) (ε/3)) ε

theorem Candidate.finish_spec {f : E → ℝ} (h : Candidate G s t q ε f)
    (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (pos : 0 < ε) :
    let out := finish G C s t q ε T L f
    G.Bounded out 1 ∧ G.net out = pair s t (q/(1+ε)) := by
  have ht : 0 < T := by exact_mod_cast (show 0 < (T:ℝ) by linarith)
  obtain ⟨net,cap⟩ := ctrl.repair ht wide ratio (by positivity) h.2
  rw [show 3*(ε/3) = ε by ring] at cap
  refine ⟨h.1.corrected cap pos.le,?_⟩
  have sub (f j : E → ℝ) : G.net (f-j) = G.net f - G.net j := by
    ext; simp [Network.net,mul_sub,sum_sub_distrib]
  change G.net (fun i => (1+ε)⁻¹ * (f - G.repairFlow C T L
    (G.net f - pair s t q) (ε/3)) i) = _
  rw [net_smul,sub,net,sub_sub_cancel]
  ext v
  simp [pair,mul_sub,mul_ite,div_eq_inv_mul]

def recover (G : Network V E) (C : I → Finset V) (s t : V) (q ε : ℝ)
    (T L : ℕ) (x : E → ℝ) (y : I × Bool → ℝ) : Finset V ⊕ (E → ℝ) :=
  let p := price G C q y
  if G.voltage p < (p s-p t)*q then .inl (G.sweep s t p q).1
  else
    let f := flow G x
    let j := G.repairFlow C T L (G.net f - pair s t q) (ε/3)
    .inr (corrected f j ε)

/-- Gap ε/(6K) suffices with a K-congestion approximator. No optimal
value or feasibility witness is supplied to the threshold query. -/
theorem recover_spec (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (hq : 0 ≤ q) (pos : 0 < ε) (hi : ε ≤ 1)
    (gap : Saddle G C s t q x y (ε/(6*K))) :
    match recover G C s t q ε T L x y with
    | .inl S => Separates s t S ∧ G.cut S < q
    | .inr f => G.Bounded f 1 ∧ G.net f = pair s t (q/(1+ε)) := by
  let p := price G C q y
  unfold recover
  dsimp only
  by_cases cheap : G.voltage p < (p s-p t)*q
  · rw [ite_eq_left cheap]
    have cut := G.sweep_spec s t p q hq cheap
    exact ⟨cut.1,cut.2.1⟩
  · rw [ite_eq_right cheap]
    have low : payoff G C s t q (response G p) y ≤ 0 := by
      rw [dual_value]
      exact sub_nonpos.mpr (not_lt.mp cheap)
    exact (candidate ctrl hk hq pos hi gap.1 (gap.scores low)).finish_spec ctrl hk ratio wide pos

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
