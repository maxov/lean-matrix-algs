import Algorithms.Graph.FairFlow.Theory.Game
import Algorithms.Graph.Congestion.Theory.CompactOracle

/-! Correct a small error in divergence. The cost of correcting the
flow is paid by decreasing the targeted saturation fraction slightly.
A bound on the remaining total shortfall controls all competing cuts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} (G : Network V E) (C : I → Finset V) (K : ℝ)

def Controls := ∀ d : V → ℝ, (∑ v, d v) = 0 →
    (∀ i, |∑ v ∈ C i, d v| ≤ G.cut (C i)) → G.Routes d K

variable {G C K} {d : V → ℝ} {r b δ u : ℝ} {hr : 0 ≤ r} {s t : V} {S : Finset V}
  {f j : E → ℝ}

theorem Controls.reindex {J : Type} (h : G.Controls C K) (π : J ≃ I) : G.Controls (C ∘ π) K := by
  intro d bal test
  apply h d bal
  intro i
  simpa using test (π.symm i)


theorem CertifiedFamily.controls {F : Finset (Finset V)} {N : ℕ}
    (h : G.CertifiedFamily F K N) : G.Controls (fun i : ↥F => i.val) K :=
  fun d bal t => h.routes d bal fun U m => t ⟨U,m⟩

theorem Controls.route (h : G.Controls C K) (bal : ∑ v, d v = 0)
    (small : G.Small C d u) (hu : 0 < u) : G.Routes d (u*K) := by
  let y := fun v => u⁻¹*d v
  have b : ∑ v, y v = 0 := by simp [y,← mul_sum,bal]
  have ok (i : I) : |∑ v ∈ C i, y v| ≤ G.cut (C i) := by
    rw [show (∑ v ∈ C i, y v) = u⁻¹ * ∑ v ∈ C i, d v from (mul_sum _ _ _).symm,
      abs_mul,abs_of_pos (inv_pos.mpr hu)]
    exact (inv_mul_le_iff₀ hu).mpr (small i)
  obtain ⟨g,eq,bd⟩ := h y b ok
  refine ⟨fun i => u*g i,?_,fun i => ?_⟩
  · rw [net_smul,eq]
    exact funext fun v => mul_inv_cancel_left₀ hu.ne' _
  rw [abs_mul,abs_of_pos hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bd i) hu.le

theorem imbalance_sum (G : Network V E) (s t : V) (S : Finset V) (f : E → ℝ) :
    ∑ v, G.imbalance s t S f v = 0 := by simp [imbalance,sum_sub_distrib,pair_sum]

def corrected (f j : E → ℝ) (δ : ℝ) (i : E) := (1+δ)⁻¹*(f i-j i)

omit [Fintype V] in
theorem correction_net (eq : G.net j = G.imbalance s t S f) :
    G.net (corrected f j δ) = pair s t ((1+δ)⁻¹*G.sent S f) := by
  have sub : G.net (f-j) = G.net f - G.net j := by ext; simp [net,mul_sub,sum_sub_distrib]
  change G.net (fun i => (1+δ)⁻¹*(f-j) i) = _
  rw [net_smul,sub,eq,imbalance,sub_sub_cancel]
  ext v
  simp [pair,mul_sub,mul_ite]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Bounded.corrected (hf : G.Bounded f 1) (hj : G.Bounded j δ) (hd : 0 ≤ δ) :
    G.Bounded (Network.corrected f j δ) 1 := by
  intro i
  rw [Network.corrected,abs_mul,abs_of_pos (by positivity : 0 < (1+δ)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < 1+δ)]
  apply (abs_sub _ _).trans
  linarith [hf i,hj i]

def shortfall (G : Network V E) (S : Finset V) (r : ℝ) (f : E → ℝ) (i : E) :=
  r * (|G.cross S i| * G.cap i) - G.cross S i * f i

omit [Fintype V] in
theorem Within.short (h : G.Within S r b hr f) :
    (∀ i, 0 ≤ G.shortfall S r f i) ∧ (∑ i, G.shortfall S r f i) ≤ b := by
  constructor
  · intro i
    have bd := h.1 i
    apply sub_nonneg.mpr
    rcases G.cross_cases S i with z|z|z <;>
      norm_num [discount,z] at bd ⊢ <;> linarith [abs_le.mp bd]
  simpa only [shortfall,sum_sub_distrib,← mul_sum] using
    (show r*(∑ i, |G.cross S i| * G.cap i) - ∑ i, G.cross S i * f i ≤ b from h.2)

omit [Fintype V] in
theorem Within.saturation (h : G.Within S r b hr f) (le : r ≤ 1)
    (hj : G.Bounded j δ) (hd : 0 ≤ δ) (hu : u ≤ r-2*δ) (i : E) :
    u * (|G.cross S i| * G.cap i) ≤
      G.cross S i * corrected f j δ i + G.shortfall S r f i := by
  have bd := h.short.1 i
  have nn := G.nonneg i
  have cap := mul_le_mul_of_nonneg_right hu nn
  have adj := mul_le_mul_of_nonneg_right
    (show (1+δ)*u ≤ r-δ by nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) hd]) nn
  have err := abs_le.mp (hj i)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+δ)).mp
  rw [mul_add,mul_left_comm (1+δ) (G.cross S i),corrected,
    mul_inv_cancel_left₀ (by positivity : (1:ℝ)+δ ≠ 0)]
  have pay := mul_nonneg hd bd
  rcases G.cross_cases S i with z|z|z <;>
    norm_num [shortfall,z] at bd pay ⊢ <;> linarith

omit [Fintype V] in
theorem Within.gap (h : G.Within S r b hr f) (le : r ≤ 1) (sep : Separates s t S)
    (eq : G.net j = G.imbalance s t S f) (hj : G.Bounded j δ) (hd : 0 ≤ δ)
    (hu : 0 ≤ u) (next : u ≤ r-2*δ) : G.Gap S u s t hu (2*b) := by
  let g := corrected f j δ
  have bd : G.Bounded g 1 := (h.bounded le).corrected hj hd
  have ne : G.net g = pair s t ((1+δ)⁻¹*G.sent S f) := correction_net eq
  intro Z hz
  have same : G.sent S g = G.sent Z g := by
    unfold sent
    rw [← net_sum,← net_sum,ne,pair_sum,pair_sum,ite_eq_left sep.1,ite_eq_right sep.2,
      ite_eq_left hz.1,ite_eq_right hz.2]
  have compare : u*G.cut S - (G.discount S u hu).cut Z ≤
      G.sent S g - G.sent Z g + 2*(∑ i, G.shortfall S r f i) := by
    simp only [cut,sent,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have lower : u*(|G.cross S i| * G.cap i) ≤ G.cross S i*g i + G.shortfall S r f i :=
      h.saturation le hj hd next i
    have nn := h.short.1 i
    have abs := abs_le.mp (bd i)
    have pos := mul_nonneg hu (G.nonneg i)
    change u * (|G.cross S i| * G.cap i) - |G.cross Z i| *
      (if G.cross S i = 0 then G.cap i else u*G.cap i) ≤ _
    rcases G.cross_cases S i with x|x|x <;> rcases G.cross_cases Z i with y|y|y <;>
      norm_num only [x,y,abs_neg,abs_zero,abs_one,ite_true,ite_false] at lower ⊢ <;> linarith
  linarith [h.short.2]

omit [Fintype V] in
theorem Within.finish (h : G.Within S r b hr f) (le : r ≤ 1) (sep : Separates s t S)
    (eq : G.net j = G.imbalance s t S f) (hj : G.Bounded j δ) (hd : 0 ≤ δ)
    {a : ℝ} (ha : 0 < a) (fraction : 1/a + δ ≤ r-2*δ)
    (tiny : ∀ i, b ≤ δ*G.cap i) : G.Fair s t a S (corrected f j δ) := by
  refine ⟨sep,(h.bounded le).corrected hj hd,⟨_,correction_net eq⟩,fun i => ?_⟩
  have lo := h.saturation le hj hd fraction i
  have cost := (single_le_sum (fun e _ => h.short.1 e) (mem_univ i)).trans
    (h.short.2.trans (tiny i))
  rw [← div_le_iff₀' ha,div_eq_inv_mul,← one_div]
  rcases G.cross_cases S i with z|z|z <;>
    norm_num [z] at lo ⊢ <;> linarith

end GraphAlgorithms.Congestion.Network
