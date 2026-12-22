import Algorithms.Graph.Congestion.Theory.Randomized

/-! Explicit powers of the size parameter. With k = b the probability
of failing to construct the hierarchy is at most 2⁻ᵇ. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network

theorem rounds_le {b : ℕ} (pos : 0 < b) :
    gameRounds b (confidence b b) ≤ 86016*b^2 := by
  unfold gameRounds confidence
  calc
    _ ≤ 6144*b*(14*b) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem quality_bound {b : ℕ} (pos : 0 < b) :
    1 ≤ qualityBound b (confidence b b) ∧ qualityBound b (confidence b b) ≤ 2^56*(b:ℝ)^7 := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast pos
  obtain ⟨hp,sm,_,ha,hb⟩ := parameters pos (confidence b b)
  have q : (1:ℝ) ≤ 16*(↑(b+1 : ℕ) : ℝ)^2 := by push_cast; nlinarith
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q ha) hb,?_⟩
  have rounds : (gameRounds b (confidence b b) : ℝ) ≤ 86016*b^2 := by
    exact_mod_cast rounds_le pos
  have z : 5*gameRounds b (confidence b b)/conductance b ≤
      5*(86016*(b:ℝ)^2)*(192*(72*b)) := by
    unfold conductance depth
    push_cast
    rw [one_div,div_inv_eq_mul]
    gcongr
  have cost : mixPrice (conductance b) (gameRounds b (confidence b b)) ≤
      (2+2*5*86016*192*72)*(b:ℝ)^3 := by
    unfold mixPrice
    calc
      _ ≤ 2+2*(5*(86016*(b:ℝ)^2)*(192*(72*b))) := by gcongr; linarith
      _ ≤ _ := by linarith [one_le_pow₀ bp (n := 3)]
  unfold qualityBound quality alpha beta depth
  push_cast
  have nn : 0 ≤ mixPrice (conductance b) (gameRounds b (confidence b b)) := by
    unfold mixPrice; positivity
  calc
    _ ≤ 16*(2*(b:ℝ))^2*(72*b*((2+2*5*86016*192*72)*(b:ℝ)^3))*(6*(72*b)) := by
      gcongr; linarith
    _ = (16*4*72*(2+2*5*86016*192*72)*6*72)*(b:ℝ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end GraphAlgorithms.Congestion.Network
