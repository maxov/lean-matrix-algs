import Algorithms.Graph.Congestion.Theory.Induced

/-! Contract the complement of A and send the residual to the added
vertex. This is the second half of the proof of LRW Lemma 5.5. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {G : Network V E}
  {ps : List (V → V)} {α β M : ℝ}

/-- A scaled pseudo-approximator on the full graph. -/
theorem scaled_pseudo (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β)) {d : V → ℝ} (hm : 0 < M)
    (test : ∀ R ∈ levels id ps, ∀ x, |∑ v ∈ block R x, d v| ≤ M * G.cut (block R x)) :
    ∃ f, G.Bounded f (M * quality (ps.length+1) α β) ∧
      ∀ v, |d v - G.net f v| ≤ M * G.degree (last id ps) v := by
  let b := fun v => M⁻¹ * d v
  have ok : ∀ R ∈ levels id ps, G.Tests R b := by
    intro R hr x
    unfold b
    rw [← mul_sum,abs_mul,abs_of_pos (inv_pos.mpr hm)]
    exact (inv_mul_le_iff₀ hm).mpr (test R hr x)
  obtain ⟨r,hr,g,eq,bound⟩ := pseudo ha hb chain ok
  refine ⟨fun e => M*g e,fun e => ?_, fun v => ?_⟩
  · rw [abs_mul,abs_of_pos hm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound e) hm.le
  simp only [G.net_smul,eq,Pi.sub_apply]
  have iden : M * b v = d v := mul_inv_cancel_left₀ hm.ne' _
  rw [mul_sub,iden,sub_sub_cancel,abs_mul,abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left (hr v) hm.le

/-- Restrict a scaled pseudo-routing to A. The imbalance on A is absorbed
by the root spokes. Their total net flow vanishes for a balanced input. -/
theorem contract (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β)) {d : V → ℝ} (A : Finset V)
    (hm : 0 < M) (bal : ∑ v ∈ A, d v = 0)
    (test : ∀ R ∈ levels id ps, ∀ x, |∑ v ∈ block R x ∩ A, d v| ≤ M * G.cut (block R x)) :
    let K := quality (ps.length+1) α β
    ∃ (f : E → ℝ) (z : V → ℝ),
      (G.induced A).Bounded f (M*K) ∧
      (∀ v ∈ A, (G.induced A).net f v - z v = d v) ∧
      (∑ v ∈ A, z v = 0) ∧
      ∀ v ∈ A, |z v| ≤ M*(K+1) * G.rootWeight (last id ps) A v := by
  let K := quality (ps.length+1) α β
  have kp : 0 ≤ K := by
    have : 0 < α := by linarith
    have : 0 < β := by linarith
    unfold K quality
    positivity
  let b := fun v => if v ∈ A then d v else 0
  have ok (R) (h : R ∈ levels id ps) (x) :
      |∑ v ∈ block R x, b v| ≤ M * G.cut (block R x) := by
    rw [show (∑ v ∈ block R x, b v) = _ from sum_ite_mem _ A d]
    exact test R h x
  obtain ⟨j,hj,rem⟩ := scaled_pseudo ha hb chain hm ok
  let f := G.restrictFlow A j
  have hf : (G.induced A).Bounded f (M*K) := hj.induced A
  let z := fun v => (G.induced A).net f v - d v
  refine ⟨f,z,hf,fun v _ => by unfold z; ring,?_,?_⟩
  · unfold z
    rw [sum_sub_distrib,G.induced_net_sum A hf,bal,sub_zero]
  intro v hv
  have h := rem v
  rw [show b v = d v from ite_eq_left hv] at h
  unfold z f
  rw [G.induced_net A j hv,abs_sub_comm]
  have del := hj.deleted (label fun x => decide (x ∈ A)) v
  obtain ⟨l,r⟩ := G.root_bounds (last id ps) A v
  refine (abs_sub_le _ (G.net j v) _).trans ((add_le_add h del).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left l hm.le
  have h₂ := mul_le_mul_of_nonneg_left r (mul_nonneg hm.le kp)
  unfold K at h₂
  unfold incident at h₂
  linarith

end GraphAlgorithms.Congestion.Network
