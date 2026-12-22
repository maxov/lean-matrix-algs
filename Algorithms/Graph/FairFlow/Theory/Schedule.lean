import Algorithms.Graph.FairFlow.Theory.Solve

/-! Explicit arithmetic parameters. X bounds the approximator
quality, Y bounds inverse accuracy, L bounds capacity-ratio bits. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] [DecidableEq E]
  {G : Network V E} {C : I → Finset V} {K ε : ℝ} {s t : V}
  {L X Y : ℕ}

def stages (L Y : ℕ) := 3 * (L + 2*(L+Y+10))
def precision (L Y : ℕ) := 8 * (stages L Y + 1) * Y
def iterations (L X Y : ℕ) := 6 * X * precision L Y

theorem precision_bits (L Y : ℕ) : precision L Y ≤ 2^(2*(L+Y+10)) := by
  have basic : L+Y+1 ≤ 2^(L+Y) := Nat.lt_two_pow_self
  have le : 8*(stages L Y+1) ≤ 2^(L+Y+10) := by
    unfold stages
    rw [pow_add]
    omega
  rw [two_mul,pow_add]
  apply Nat.mul_le_mul le
  rw [pow_add]
  omega

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem Ratio.tiny (h : G.Ratio L) (Y : ℕ) (yp : 0 < Y) (i : E) :
    G.allowance (stages L Y) ≤ (1/(precision L Y : ℝ))*G.cap i := by
  let J := 2*(L+Y+10)
  have p : 0 < (precision L Y : ℝ) := by unfold precision; positivity
  have b : (precision L Y : ℝ) ≤ 2^J := by exact_mod_cast precision_bits L Y
  have vol : 0 ≤ ∑ e, G.cap e := sum_nonneg fun e _ => G.nonneg e
  have size := h i
  have le : ((3/4:ℝ)^3)^(L+J) ≤ (1/2)^(L+J) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [allowance,stages,pow_mul]
  apply (mul_le_mul_of_nonneg_right le vol).trans
  rw [div_pow,one_pow,one_div,one_div,inv_mul_le_iff₀ (by positivity),pow_add,
    ← mul_assoc,mul_assoc _ _ (G.cap i)]
  have m : 1 ≤ (2:ℝ)^J * (↑(precision L Y))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div p).mpr b
  calc
    _ ≤ 2^L*G.cap i := by linarith
    _ ≤ 2^L * ((2:ℝ)^J * (↑(precision L Y))⁻¹ * G.cap i) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (G.nonneg _) m) (by positivity)
    _ = _ := by ring

theorem scheduled_accuracy (L : ℕ) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y)
    (yp : 0 < Y) :
    let δ := 1 / (precision L Y : ℝ)
    1/(1+ε) + δ ≤ 1 - 2*δ*(stages L Y+1:ℝ) := by
  have low : 1/(Y:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pos).mp inv
  have part : 1/(1+ε) ≤ 1-ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let z := stages L Y
  have extra : (2*((z:ℝ)+1)+1) * (1/(precision L Y:ℝ)) ≤ (1/Y)/2 := by
    unfold precision
    push_cast
    change (2*((z:ℝ)+1)+1) * (1/(8*(z+1:ℝ)*Y)) ≤ _
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) z]
  dsimp only
  unfold z at extra
  linarith

theorem schedule_bounds (L : ℕ) (xp : 0 < X) (yp : 0 < Y) (qual : K ≤ X) :
    let F := precision L Y
    let T := iterations L X Y
    0 < T ∧ 4*K ≤ T ∧ 0 < 1/(F:ℝ) ∧ 2*(1/(T:ℝ))*K ≤ (1/F)/3 := by
  have fp : 0 < precision L Y := by unfold precision; positivity
  have f1 : (1:ℝ) ≤ precision L Y := by exact_mod_cast fp
  simp only [iterations,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left f1 (Nat.cast_nonneg (α := ℝ) X)]
  field_simp
  linarith

def fairAlgorithm (G : Network V E) (C : I → Finset V) (s t : V) (L X Y : ℕ) :=
  G.fairSolve C s t (iterations L X Y) L (stages L Y) (1/(precision L Y : ℝ))

theorem Controls.fairAlgorithm (h : G.Controls C K) (ne : s ≠ t) (ratio : G.Ratio L)
    (xp : 0 < X) (qual : K ≤ X) (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let (S,f) := G.fairAlgorithm C s t L X Y
    G.Fair s t (1+ε) S f := by
  obtain ⟨ht,wide,hd,acc⟩ := schedule_bounds L xp yp qual
  exact h.solve ne ht wide ratio hd acc (by positivity) (scheduled_accuracy L pos hi inv yp)
    (ratio.tiny Y yp)

end GraphAlgorithms.Congestion.Network
