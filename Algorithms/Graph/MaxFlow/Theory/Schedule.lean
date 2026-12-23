import Algorithms.Graph.FairFlow.Theory.Schedule

/-! The discount gap decreases geometrically. A logarithmic number of
refinements in inverse accuracy suffices. Choose the precision to pay
exactly half the requested relative error at the worst allowed accuracy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open Finset
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [DecidableEq E]
    {G : Network V E} {C : I → Finset V} {K ε : ℝ} {u v : V} {b X Y : ℕ}

def stages (b Y : ℕ) := 6*(b+Y.log2+4)
def precision (b Y : ℕ) := (4*stages b Y+6)*Y
def iterations (b X Y : ℕ) := 6*X*precision b Y
def lengthScale (b Y : ℕ) := iterations b (2^56*b^7) Y

theorem precision_bits (b Y : ℕ) : precision b Y ≤ 2^((b+Y.log2+7)+(Y.log2+1)) := by
  rw [pow_add]
  apply Nat.mul_le_mul _ (Nat.lt_log2_self (n := Y)).le
  have h := Nat.lt_two_pow_self (n := b+Y.log2)
  rw [pow_add]
  unfold stages
  omega

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem tiny (ratio : G.Ratio b) (Y : ℕ) (yp : 0 < Y) (i : E) :
    G.allowance (stages b Y) ≤ (1/(precision b Y : ℝ))*G.cap i := by
  let j := (b+Y.log2+7)+(Y.log2+1)
  have p : 0 < (precision b Y : ℝ) := by unfold precision; positivity
  have small : (precision b Y : ℝ) ≤ 2^j := by exact_mod_cast precision_bits b Y
  have vol : 0 ≤ ∑ e, G.cap e := sum_nonneg fun e _ => G.nonneg e
  have steps : stages b Y = 3*(b+j) := by unfold stages j; omega
  have shrink : ((3/4:ℝ)^3)^(b+j) ≤ (1/2)^(b+j) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [allowance,steps,pow_mul]
  apply (mul_le_mul_of_nonneg_right shrink vol).trans
  rw [div_pow,one_pow,one_div,one_div,inv_mul_le_iff₀ (by positivity),pow_add,
    ← mul_assoc,mul_assoc _ _ (G.cap i)]
  have m : 1 ≤ (2:ℝ)^j * (↑(precision b Y))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div p).mpr small
  calc
    _ ≤ 2^b * G.cap i := by linarith [ratio i]
    _ ≤ 2^b * ((2:ℝ)^j * (↑(precision b Y))⁻¹ * G.cap i) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (G.nonneg _) m) (by positivity)
    _ = _ := by ring

theorem accuracy (b : ℕ) (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let δ := 1 / (precision b Y : ℝ)
    1/(1+ε) + δ ≤ 1 - 2*δ*(stages b Y+1:ℝ) := by
  have low : 1/(Y:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pos).mp inv
  have part : 1/(1+ε) ≤ 1-ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have exactFee : (2*((stages b Y:ℝ)+1)+1) * (1/(precision b Y:ℝ)) = (1/Y)/2 := by
    unfold precision
    push_cast
    field_simp
    ring
  dsimp only
  linarith

theorem fair (h : G.Controls C K) (ne : u ≠ v) (ratio : G.Ratio b)
    (xp : 0 < X) (qual : K ≤ X) (yp : 0 < Y) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let z := G.fairSolve C u v (iterations b X Y) b (stages b Y) (1/(precision b Y : ℝ))
    G.Fair u v (1+ε) z.1 z.2 := by
  have fp : 0 < precision b Y := by unfold precision; positivity
  have f1 : (1:ℝ) ≤ precision b Y := by exact_mod_cast fp
  have wide : 4*K ≤ iterations b X Y := by
    simp only [iterations,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left f1 (Nat.cast_nonneg (α := ℝ) X)]
  have acc : 2*(1/(iterations b X Y:ℝ))*K ≤ (1/(precision b Y:ℝ))/3 := by
    simp only [iterations,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  exact h.solve ne (by unfold iterations; positivity) wide ratio (by positivity) acc
    (by positivity) (accuracy b yp pos hi inv) (tiny ratio Y yp)

end GraphAlgorithms.Congestion.Network.MaxFlow
