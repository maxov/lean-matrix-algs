import Algorithms.Graph.FairFlow.Theory.Boost

/-! A max-flow threshold as a box-simplex game in the form of
Jambulapati and Tian, [§2.2](https://arxiv.org/abs/2303.15627).
Each column has ℓ₁ norm at most 1/2. A closed test uses the requested
flow as denominator so a separated pair has unit normalized deficit.
This avoids any connectivity hypothesis or preliminary cut search. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    (G : Network V E) (C : I → Finset V) (s t : V) (q : ℝ)

def Box (x : E → ℝ) := ∀ i, |x i| ≤ 1
def Simplex (y : I → ℝ) := (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1

def flow (x : E → ℝ) (e : E) := G.cap e * x e

def scale (i : I) := if G.cut (C i) = 0 then q else 2 * G.cut (C i)

def score (x : E → ℝ) (j : I × Bool) :=
  signOf j.2 * (∑ v ∈ C j.1, (pair s t q - G.net (flow G x)) v) / scale G C q j.1

def coefficient (e : E) (j : I × Bool) :=
  -(signOf j.2 * (G.cross (C j.1) e * G.cap e)) / scale G C q j.1

def offset (j : I × Bool) :=
  signOf j.2 * (∑ v ∈ C j.1, pair s t q v) / scale G C q j.1

def payoff (x : E → ℝ) (y : I × Bool → ℝ) :=
  ∑ j, y j * score G C s t q x j

def Saddle (x : E → ℝ) (y : I × Bool → ℝ) (η : ℝ) :=
  Box x ∧ Simplex y ∧ ∀ z w, Box z → Simplex w →
    payoff G C s t q x w ≤ payoff G C s t q z y + η

omit [Fintype V] [Fintype I] in
theorem score_eq (x : E → ℝ) (j : I × Bool) :
    score G C s t q x j = offset G C s t q j + ∑ e, x e * coefficient G C q e j := by
  simp only [score,Pi.sub_apply,sum_sub_distrib,net_sum,offset,coefficient,
    flow,mul_sub,sub_div,mul_sum,sum_div]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype V] [Fintype I] in
theorem column_norm (j : I × Bool) :
    (∑ e, |coefficient G C q e j|) ≤ 1/2 := by
  have sign : |signOf j.2| = 1 := by simp [signOf]; split <;> simp
  simp only [coefficient,abs_div,abs_neg,abs_mul,sign,one_mul,abs_of_nonneg (G.nonneg _)]
  rw [← sum_div]
  change G.cut (C j.1) / |scale G C q j.1| ≤ _
  rcases (G.cut_nonneg (C j.1)).eq_or_lt with h|h
  · rw [← h,zero_div]; norm_num
  rw [scale,ite_eq_right h.ne',abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith

def price (y : I × Bool → ℝ) (v : V) :=
  ∑ j, if v ∈ C j.1 then y j * signOf j.2 / scale G C q j.1 else 0

/-- Both matrix actions factor through the graph incidence and test
operators. The dual response minimizes the payoff by saturating edges. -/
theorem payoff_eq (x : E → ℝ) (y : I × Bool → ℝ) :
    let p := price G C q y
    payoff G C s t q x y =
      (p s-p t)*q - ∑ e, G.gradient p e * flow G x e := by
  intro p
  rw [← pair_price,← net_price,← sum_sub_distrib]
  simp only [← mul_sub]
  change _ = ∑ v, p v * (pair s t q - G.net (flow G x)) v
  simp only [p,price,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,score]
  ring

def response (p : V → ℝ) (e : E) : ℝ := if G.gradient p e < 0 then -1 else 1

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem response_box (p : V → ℝ) : Box (response G p) := by
  intro e
  unfold response
  split <;> simp

theorem dual_value (y : I × Bool → ℝ) :
    let p := price G C q y
    payoff G C s t q (response G p) y = (p s-p t)*q - G.voltage p := by
  intro p
  have resp : flow G (response G p) = G.downhill p := by
    ext e
    unfold flow response downhill
    split <;> ring
  rw [payoff_eq,resp,downhill_price]

variable {G C s t q} {x : E → ℝ} {y : I × Bool → ℝ} {η : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem flow_bounded (h : Box x) : G.Bounded (flow G x) 1 := by
  intro e
  rw [flow,abs_mul,abs_of_nonneg (G.nonneg e),one_mul]
  exact mul_le_of_le_one_right (G.nonneg _) (h e)

omit [Fintype V] in
theorem Saddle.scores (gap : Saddle G C s t q x y η)
    (low : payoff G C s t q (response G (price G C q y)) y ≤ 0) :
    ∀ j, score G C s t q x j ≤ η := by
  classical
  intro j
  let pure := fun i : I × Bool => if i = j then (1:ℝ) else 0
  have ok : Simplex pure := ⟨fun _ => by unfold pure; split <;> norm_num,by simp [pure]⟩
  have bd := gap.2.2 _ pure (response_box G (price G C q y)) ok
  have eq : payoff G C s t q x pure = score G C s t q x j := by simp [payoff,pure,ite_mul]
  rw [eq] at bd
  linarith

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
