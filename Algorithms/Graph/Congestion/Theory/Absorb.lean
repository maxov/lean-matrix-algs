import Algorithms.Graph.Congestion.Theory.Induced

/-! General supply and mixing lemmas for scalar transshipment. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

/-- Every vertex supplies b and may absorb up to w. -/
def Absorbs (b w : V → ℝ) (k : ℝ) : Prop :=
  ∃ r : V → ℝ, (∀ v, 0 ≤ r v ∧ r v ≤ w v) ∧ G.Routes (b-r) k

variable [Fintype V]

def Mixing (w : V → ℝ) (c : ℝ) : Prop :=
  ∀ d : V → ℝ, (∑ v, d v) = 0 → (∀ v, |d v| ≤ w v) → G.Routes d c

variable {G} {b w u : V → ℝ} {k c : ℝ}

omit [Fintype V] in
theorem Absorbs.bound (h : G.Absorbs b w k) (S : Finset V) :
    ∑ v ∈ S, b v ≤ k * G.cut S + ∑ v ∈ S, w v := by
  obtain ⟨r,hr,f,eq,hf⟩ := h
  have ub := (le_abs_self _).trans (hf.cut_le S)
  rw [eq] at ub
  simp only [Pi.sub_apply,sum_sub_distrib] at ub
  linarith [sum_le_sum (s := S) fun v _ => (hr v).2]

theorem absorbs_of_cuts (hn : ∀ v, 0 ≤ b v) (hw : ∀ v, 0 ≤ w v) (hk : 0 ≤ k)
    (h : ∀ S : Finset V, ∑ v ∈ S, b v ≤ k * G.cut S + ∑ v ∈ S, w v) :
    G.Absorbs b w k := by
  let z := fun v => w v * (1/2)
  have test (S : Finset V) :
      |∑ v ∈ S, (b v - z v)| ≤ k * G.cut S + ∑ v ∈ S, z v := by
    unfold z
    rw [sum_sub_distrib,← sum_mul,abs_le]
    have lo := sum_nonneg (s := S) fun v _ => hn v
    constructor <;> linarith [h S,mul_nonneg hk (G.cut_nonneg S)]
  obtain ⟨f,hf,err⟩ := G.route_slack (fun v => b v - z v) z
    (fun v => mul_nonneg (hw v) (by norm_num)) hk test
  refine ⟨b - G.net f, ?_, f, ?_, hf⟩
  · intro v
    have := abs_le.mp (err v)
    unfold z at this
    rw [Pi.sub_apply]
    constructor <;> linarith
  ext v
  simp

omit [Fintype V] in
theorem Absorbs.lift {A : Finset V} (h : (G.induced A).Absorbs b w k) (hk : 0 ≤ k) :
    G.Absorbs b w k := by
  obtain ⟨r,hr,f,eq,hf⟩ := h
  exact ⟨r,hr,f,eq,hf.lift A hk⟩

/-- LRW Claim B.3 in a form that works for arbitrary pointwise slack.
A balanced perturbation up to u+b can be routed by first leaving a
residual bounded by u+w, then applying the original mixing theorem. -/
theorem Absorbs.mix (h : G.Absorbs b w k) (hk : 0 ≤ k)
    (nn : ∀ v, 0 ≤ u v + w v) {a : ℝ} (ha : 0 < a)
    {z : V → ℝ} (le : ∀ v, u v + w v ≤ a * z v)
    (mix : G.Mixing z c) : G.Mixing (u+b) (k+a*c) := by
  intro d zero bd
  have test (S : Finset V) :
      |∑ v ∈ S, d v| ≤ k * G.cut S + ∑ v ∈ S, (u v + w v) := by
    have ub := (abs_sum_le_sum_abs d S).trans (sum_le_sum fun v _ => bd v)
    simp only [Pi.add_apply,sum_add_distrib] at ub ⊢
    linarith [h.bound S]
  obtain ⟨f,hf,rem⟩ := G.route_slack d (fun v => u v + w v) nn hk test
  let r := fun v => a⁻¹ * (d v - G.net f v)
  have bal : ∑ v, r v = 0 := by
    unfold r
    rw [← mul_sum,sum_sub_distrib,G.net_total,zero,sub_zero,mul_zero]
  have cap (v : V) : |r v| ≤ z v := by
    unfold r
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha)]
    exact (inv_mul_le_iff₀ ha).mpr ((rem v).trans (le v))
  obtain ⟨g,eq,hg⟩ := mix r bal cap
  refine ⟨f + (fun e => a * g e),?_,hf.add ?_⟩
  · rw [net_add,net_smul,eq]
    ext v
    simp [r,mul_inv_cancel_left₀ ha.ne']
  intro e
  rw [abs_mul,abs_of_pos ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg e) ha.le

end GraphAlgorithms.Congestion.Network
