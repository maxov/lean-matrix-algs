import Algorithms.Graph.Congestion.Theory.Parameters

/-! Maximum flow from a residual certificate. Section 6 invokes a
solver from outside LRW. These lemmas isolate the cut, capacity and
residual obligations of such a solver. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {s t : V} {S : Finset V} {f : E → ℝ} {q ε K : ℝ}
  {ps : List (V → V)}

/-- A primal solution with a universal upper bound on the value of
every other feasible flow. -/
def ApproxMax (G : Network V E) (s t : V) (ε q : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ q ∧ G.Bounded f 1 ∧ G.net f = pair s t q ∧
    ∀ y, G.Routes (pair s t y) 1 → y ≤ (1+ε)*q

omit [Fintype V] in
theorem value_le_cut (sep : Separates s t S) (h : G.Routes (pair s t q) 1) :
    q ≤ G.cut S := by
  obtain ⟨f,eq,bd⟩ := h
  have b := (le_abs_self _).trans (bd.cut_le S)
  rwa [eq,pair_sum,ite_eq_left sep.1,ite_eq_right sep.2,sub_zero,one_mul] at b

omit [Fintype V] in
theorem Fair.value (h : G.Fair s t (1+ε) S f) (pos : 0 ≤ ε) :
    ∃ q, G.ApproxMax s t ε q f ∧ G.cut S ≤ (1+ε)*q := by
  obtain ⟨q,eq⟩ := h.conserves
  have bd := sum_le_sum (s := univ) fun e _ => h.across e
  rw [← mul_sum,← net_sum,eq,pair_sum,ite_eq_left h.sep.1,ite_eq_right h.sep.2,sub_zero] at bd
  change G.cut S ≤ _ at bd
  have qp : 0 ≤ q := nonneg_of_mul_nonneg_right ((G.cut_nonneg S).trans bd) (by linarith)
  exact ⟨q,⟨qp,h.feasible,eq,fun _ f => (value_le_cut h.sep f).trans bd⟩,bd⟩

structure Residual (G : Network V E) (ps : List (V → V)) (K : ℝ)
    (s t : V) (ε q : ℝ) (f : E → ℝ) (S : Finset V) : Prop where
  pos : 0 ≤ q
  cap : G.Bounded f 1
  sep : Separates s t S
  cut : G.cut S ≤ (1+ε/3)*q
  small : G.Below ps (pair s t q - G.net f) (ε/(3*K))

theorem residual_exists (G : Network V E) (ps : List (V → V)) (hk : 0 < K)
    (ne : s ≠ t) (he : 0 < ε) : ∃ q f S, G.Residual ps K s t ε q f S := by
  obtain ⟨S,f,h⟩ := G.exists_fair ne (by linarith : 1 ≤ 1+ε/3)
  obtain ⟨q,⟨pos,bd,eq,_⟩,cut⟩ := h.value (by positivity)
  refine ⟨q,f,S,pos,bd,h.sep,cut,?_⟩
  intro P _ x
  rw [eq,sub_self]
  simp only [Pi.zero_apply,sum_const_zero,abs_zero]
  exact mul_nonneg (by positivity) (G.cut_nonneg _)

theorem Residual.finish (h : G.Residual ps K s t ε q f S) (approx : G.Approximates ps K)
    (hk : 0 < K) (he : 0 < ε) (le : ε ≤ 1) :
    ∃ j, G.ApproxMax s t ε (q/(1+ε/3)) j ∧ G.cut S ≤ (1+ε)*(q/(1+ε/3)) := by
  obtain ⟨g,eq,bd⟩ := approx.correct h.cap (by positivity) h.small
  rw [show ε/(3*K)*K = ε/3 by field_simp] at bd
  let a := 1+ε/3
  have ap : 0 < a := by unfold a; positivity
  have ub : G.cut S ≤ (1+ε)*(q/a) := by
    apply h.cut.trans
    rw [← mul_div_assoc,le_div_iff₀ ap]
    unfold a
    linarith [mul_le_mul_of_nonneg_right
      (show (1+ε/3)^2 ≤ 1+ε by nlinarith) h.pos]
  refine ⟨fun e => a⁻¹*g e,⟨div_nonneg h.pos ap.le,?_,?_,
    fun _ f => (value_le_cut h.sep f).trans ub⟩,ub⟩
  · intro e
    rw [abs_mul,abs_of_pos (inv_pos.mpr ap),one_mul]
    exact (inv_mul_le_iff₀ ap).mpr (bd e)
  rw [net_smul,eq]
  ext v
  simp [pair,mul_sub,mul_ite,div_eq_inv_mul,a]

end GraphAlgorithms.Congestion.Network
