import Algorithms.Graph.FairFlow.Theory.Transport

/-! Geometric residual correction followed by exact tree routing.
With L bits of capacity ratio, L passes and a single forest solve
produce the required divergence and congestion at most three. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E)

def Ratio (L : ℕ) := ∀ i, 2 * (∑ e, G.cap e) ≤ 2^L * G.cap i

omit [Fintype V] in
theorem cut_total (A : Finset V) : G.cut A ≤ ∑ e, G.cap e := by
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_left (G.nonneg _)
  rcases G.cross_cases A i with h|h|h <;> norm_num [h]

variable {G} {K : ℝ} {C : I → Finset V} {L T : ℕ} {d : V → ℝ}

theorem Routes.total_abs (h : G.Routes d 1) :
    ∑ v, |d v| ≤ 2 * ∑ e, G.cap e := by
  let S := univ.filter fun v => 0 ≤ d v
  have bal := h.balanced
  obtain ⟨f,eq,bd⟩ := h
  have m := bd.cut_le S
  rw [eq,one_mul] at m
  have sum : (∑ v, |d v|) = 2 * (∑ v ∈ S, d v) - ∑ v, d v := by
    unfold S
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split
    next hp => rw [abs_of_nonneg hp]; ring
    next hn => rw [abs_of_neg (not_le.mp hn)]; ring
  linarith [(le_abs_self _).trans (m.trans (G.cut_total S))]

variable [DecidableEq E]

def boost (G : Network V E) (C : I → Finset V) (T : ℕ) : ℕ → (V → ℝ) → (E → ℝ)
  | 0,d => G.treeRoute d
  | k+1,d =>
    let f := G.onePass C T d
    let g := boost G C T k (fun v => 2*(d-G.net f) v)
    f + (fun i => (1/2:ℝ)*g i)

theorem Controls.boost_spec (h : G.Controls C K) (ht : 0 < T) (wide : 4*K ≤ T)
    (feas : G.Routes d 1) (k : ℕ) :
    let f := G.boost C T k d
    G.net f = d ∧ ∀ i, |f i| ≤ 2*G.cap i + (2*∑ e, G.cap e)/2^k := by
  induction k generalizing d with
  | zero =>
    have total := feas.total_abs
    obtain ⟨g,eq,_⟩ := feas
    have r := G.treeRoute_spec ⟨g,eq⟩
    refine ⟨r.1,fun i => (r.2 i).trans (total.trans ?_)⟩
    simp [G.nonneg i]
  | succ k ih =>
    let f := G.onePass C T d
    obtain ⟨bf,next⟩ := h.reduce ht wide feas
    let g := G.boost C T k (fun v => 2*(d-G.net f) v)
    obtain ⟨eg,bg⟩ := ih next
    change G.net g = _ at eg
    rw [boost]
    dsimp only
    refine ⟨?_,fun i => ?_⟩
    · change G.net (f + fun i => (1/2:ℝ)*g i) = d
      rw [net_add,net_smul,eg]
      ext v
      change G.net f v + (1/2:ℝ)*(2*(d v-G.net f v)) = d v
      ring
    change |f i + (1/2:ℝ)*g i| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),pow_succ,← div_div]
    have a : |f i| ≤ 1 * G.cap i := bf i
    have b : |g i| ≤ _ := bg i
    linarith

def repairFlow (G : Network V E) (C : I → Finset V) (T L : ℕ) (d : V → ℝ) (κ : ℝ) :=
  let f := G.boost C T L (fun v => κ⁻¹*d v)
  fun i => κ*f i

theorem Controls.repair (h : G.Controls C K) (ht : 0 < T) (wide : 4*K ≤ T)
    (ratio : G.Ratio L) {κ : ℝ} (pos : 0 < κ) (feas : G.Routes d κ) :
    let f := G.repairFlow C T L d κ
    G.net f = d ∧ G.Bounded f (3*κ) := by
  have y := feas.scale (inv_pos.mpr pos).le
  rw [inv_mul_cancel₀ pos.ne'] at y
  obtain ⟨eq,cap⟩ := h.boost_spec ht wide y L
  unfold repairFlow
  dsimp only
  refine ⟨?_,fun i => ?_⟩
  · rw [net_smul,eq]
    exact funext fun v => mul_inv_cancel_left₀ pos.ne' _
  rw [abs_mul,abs_of_pos pos,mul_comm 3,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have b := (div_le_iff₀' (by positivity : 0 < (2:ℝ)^L)).mpr (ratio i)
  linarith [cap i]

end GraphAlgorithms.Congestion.Network
