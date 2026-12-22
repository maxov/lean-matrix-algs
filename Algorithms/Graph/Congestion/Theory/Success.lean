import Algorithms.Graph.Congestion.Theory.Run

/-! Success of the cut-matching procedure. The event bound is on
all tapes, including those on which the game terminates early. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A : Finset V} {φ : ℝ} {n b : ℕ}
  {step : Position V → (V → Bool) → Position V}

theorem Game.success (g : G.Game P A φ n) (unit : ∀ e, 1 ≤ G.cap e)
    {s : Position V} (h : G.Legal P A φ n n s)
    (good : 4 * (Fintype.card V : ℝ) * G.gamePotential P A s ≤ 1) :
    G.CutMatchingAt P A (A \ s.active) φ n 2 := by
  have hp := g.hp
  have time := g.time
  have nt : 0 < (n:ℝ) := by linarith
  refine ⟨sdiff_subset,?_,?_,?_⟩
  · rw [sum_sdiff_eq_sub h.subset]
    have eq := g.params.2.2
    have c := h.cost
    rw [eq] at c
    simpa only [weight,one_div,inv_mul_eq_div] using c
  · rw [sum_sdiff_eq_sub h.subset]
    exact h.size
  by_cases z : G.stopped P A s.active
  · left
    rw [sum_sdiff_eq_sub h.subset]
    exact z
  right
  rw [Finset.sdiff_sdiff_eq_self h.subset]
  have gap (u) : masked s.active (G.rootWeight P A) u = 0 ∨
      1 ≤ masked s.active (G.rootWeight P A) u := by
    unfold masked
    split
    · exact G.degree_gap unit _ _
    exact .inl rfl
  simp only [gamePotential,z,↓reduceIte] at good
  intro d bal bd
  obtain ⟨f,eq,load⟩ := h.transport.mixing (by positivity) gap good d bal bd
  exact ⟨f,eq,load.mono (by field_simp; linarith)⟩

open Classical in
def failure (G : Network V E) (P : V → V) (A : Finset V) (φ : ℝ) (n : ℕ)
    (step : Position V → (V → Bool) → Position V) (t : Fin n → V → Bool) : ℝ :=
  if G.CutMatchingAt P A (A \ (play step n (.start A) t).active) φ n 2 then 0 else 1

theorem Strategy.markov (h : G.Strategy P A φ n step) (g : G.Game P A φ n)
    (unit : ∀ e, 1 ≤ G.cap e) (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b) :
    av (G.failure P A φ n step) ≤ (1-1/(6144*b))^n *
      (4*(Fintype.card V : ℝ)^2*(G.weight P A)^2) := by
  have point (t : Fin n → V → Bool) : G.failure P A φ n step t ≤
      4*(Fintype.card V : ℝ)*G.gamePotential P A (play step n (.start A) t) := by
    have ok : G.Legal P A φ n n (play step n (.start A) t) := by
      simpa only [zero_add] using play_invariant (h.stable g) g.start t
    unfold failure
    split
    · exact mul_nonneg (by positivity) (game_nn _ _ _ _)
    next bad => exact (lt_of_not_ge (mt (g.success unit ok) bad)).le
  apply (av_mono point).trans
  rw [av_mul]
  apply (mul_le_mul_of_nonneg_left (h.expected g size pos n) (by positivity)).trans
  exact le_of_eq (by ring)

def gameRounds (b c : ℕ) := (6144*b)*(3*b+c)

theorem gameRounds_ge (pos : 0 < b) (c : ℕ) : 2 ≤ gameRounds b c := by
  unfold gameRounds
  exact le_trans (by omega : 2 ≤ 6144*b) (Nat.le_mul_of_pos_right _ (by omega))

theorem Strategy.probability {c : ℕ} (h : G.Strategy P A φ n step) (g : G.Game P A φ n)
    (unit : ∀ e, 1 ≤ G.cap e) (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b)
    (vol : G.weight P A < 2^b) (count : n = gameRounds b c) :
    av (G.failure P A φ n step) ≤ 1/2^c := by
  apply (h.markov g unit size pos).trans
  have dim : 4*(Fintype.card V : ℝ)^2 ≤ 2^b := by
    by_cases z : Fintype.card V = 0
    · simp [z]
    have ge : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    nlinarith [mul_le_mul_of_nonneg_right ge (sq_nonneg (Fintype.card V : ℝ))]
  have s : 4*(Fintype.card V : ℝ)^2*(G.weight P A)^2 ≤ (2:ℝ)^(3*b) := by
    apply (mul_le_mul dim (pow_le_pow_left₀ g.pos.le vol.le 2) (sq_nonneg _) (by positivity)).trans
    rw [← pow_mul,← pow_add,show b+b*2 = 3*b by omega]
  have half : (1-1/(6144*(b:ℝ)))^(6144*b)*2 ≤ 1 := by
    simpa using decay_half (6144*b) (by omega)
  have bp : (1:ℝ) ≤ b := by exact_mod_cast pos
  have nn : 0 ≤ 1-1/(6144*(b:ℝ)) :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < 6144*b)).mpr (by linarith))
  apply (mul_le_mul_of_nonneg_left s (pow_nonneg nn n)).trans
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,count,gameRounds,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) half

theorem Game.exists_cut {c : ℕ} (hc : 0 < c) (g : G.Game P A φ n) (unit : ∀ e, 1 ≤ G.cap e)
    (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b) (vol : G.weight P A < 2^b)
    (count : n = gameRounds b c) : ∃ R, G.CutMatchingAt P A R φ n 2 := by
  obtain ⟨step,h⟩ := g.strategy
  have bound := h.probability g unit size pos vol count
  by_contra! bad
  unfold failure at bound
  simp [bad] at bound
  have lt : (1:ℝ) < 2^c := one_lt_pow₀ (by norm_num) hc.ne'
  exact (not_le.mpr ((div_lt_one (by positivity : (0:ℝ) < 2^c)).mpr lt)) (by rwa [one_div])

end GraphAlgorithms.Congestion.Network
