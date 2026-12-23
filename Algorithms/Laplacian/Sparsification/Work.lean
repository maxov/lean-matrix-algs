import Algorithms.Laplacian.Sparsification.Width
import Algorithms.Laplacian.Resistance.Bounds

/-! Simplify the full clock into preprocessing and output terms. The
inverse-square accuracy dependence multiplies the vertex term alone. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib GraphAlgorithms.Elim Resistance
variable {n m K Y : ℕ}

private theorem level_bounds (n m K : ℕ) :
    levels m K ≤ levels (m+n) K ∧ Nat.clog 2 m ≤ levels (m+n) K ∧
    Nat.clog 2 K ≤ levels (m+n) K := by
  have := Nat.clog_monotone 2 (Nat.le_add_right m n)
  unfold levels
  omega

theorem sample_count (n m K Y : ℕ) :
    draws n m K Y ≤ 48*levels (m+n) K*n*Y^2 :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (level_bounds ..).1)
    (Nat.sub_le ..))

theorem ticket_bits (n m K Y : ℕ) :
    drawBits m (draws n m K Y) K ≤ 11*levels (m+n) K + 2*Nat.clog 2 Y := by
  let l := levels (m+n) K
  have pos : 1 ≤ l := levels_pos ..
  have cap : m+n ≤ 2^l := (Nat.le_pow_clog Nat.one_lt_two _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold l levels; omega))
  have hm : m ≤ 2^l := (Nat.le_add_right ..).trans cap
  have hn : n ≤ 2^l := (Nat.le_add_left ..).trans cap
  have hk : K ≤ 2^l := (Nat.le_pow_clog Nat.one_lt_two _).trans
    (Nat.pow_le_pow_right (by decide) (level_bounds n m K).2.2)
  have d : draws n m K Y ≤ 2^(6+l+l+Nat.clog 2 Y*2) := by
    refine (sample_count ..).trans ?_
    simp only [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le) hn)
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  apply Nat.clog_le_of_le_pow
  have high := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2:ℕ)) hm) d) hk
  rw [show 2*2^l = 2^(1+l) by rw [pow_add,pow_one],← pow_add,← pow_add] at high
  exact high.trans (Nat.pow_le_pow_right (by decide) (by change _ ≤ 11*l+_; omega))

theorem Dimensions.coins_le (d : Dimensions) :
    let L := levels (d.m+d.n) d.K
    d.coins ≤ 700000*(cubic d.n d.m d.K * L) + d.count*d.m +
      (11*L + 2*Nat.clog 2 d.Y)*d.requested :=
  Nat.add_le_add (bitCount_le ..) (Nat.mul_le_mul_right _ (ticket_bits ..))

private theorem preprocess (n m K : ℕ) (W : ℝ) :
    onlineScoresCost n m (probes m K) K 2 W (1/2) ≤
      164000000000 * ((m+n+1)*levels (m+n) K^5 + m*prepareBits W (1/2)) := by
  let l := levels (m+n) K
  have lo : 1 ≤ l := levels_pos ..
  have first : probes m K ≤ 512*l := by
    have := (level_bounds n m K).1
    unfold probes rows
    unfold l
    omega
  have second : bits m 2 + 1 ≤ 4*l := by
    have := Nat.clog_monotone 2 (Nat.le_add_right m n)
    unfold bits
    rw [show Nat.clog 2 2 = 1 by decide]
    unfold l levels at *
    omega
  have h : l+probes m K*(bits m 2+1) ≤ 2049*l^2 := by
    have u := Nat.mul_le_mul first second
    rw [show 512*l*(4*l) = 2048*l^2 by ring] at u
    have : l ≤ l^2 := by simpa using (Nat.pow_le_pow_right lo (by decide : 1 ≤ 2))
    omega
  apply (onlineScoresCost_le ..).trans
  have a := Nat.mul_le_mul_left ((m+n+1)*l^3) h
  rw [show (m+n+1)*l^3*(2049*l^2) = 2049*((m+n+1)*l^5) by ring] at a
  change 80000000 * ((m+n+1)*l^3*(l+probes m K*(bits m 2+1))+m*prepareBits W (1/2)) ≤
    164000000000 * ((m+n+1)*l^5 + m*prepareBits W (1/2))
  omega

def workload (n m K Y : ℕ) (W : ℝ) :=
  let l := levels (m+n) K
  (m+n+1)*l^5 + m*prepareBits W (1/2) + n*l*Y^2*(l+Nat.clog 2 Y)

theorem fuel_bound (d : Dimensions) (W : ℝ) :
    d.fuel W + 25 ≤ 165000000000 * workload d.n d.m d.K d.Y W := by
  let l := levels (d.m+d.n) d.K
  have pos : 1 ≤ l := levels_pos ..
  have terms : 10*Nat.clog 2 d.m + 16*drawBits d.m d.requested d.K + 60 ≤
      246*(l+Nat.clog 2 d.Y) := by
    have := (level_bounds d.n d.m d.K).2.1
    have hd := ticket_bits d.n d.m d.K d.Y
    unfold l at *
    unfold Dimensions.requested
    omega
  have stage := Nat.mul_le_mul (sample_count d.n d.m d.K d.Y) terms
  rw [show 48*levels (d.m+d.n) d.K*d.n*d.Y^2*(246*(l+Nat.clog 2 d.Y)) =
    11808*(d.n*l*d.Y^2*(l+Nat.clog 2 d.Y)) by unfold l; ring] at stage
  have base := preprocess d.n d.m d.K W
  have low : d.m+d.n+1 ≤ (d.m+d.n+1)*l^5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
  unfold Dimensions.fuel Dimensions.count stageTime workload
  unfold Dimensions.requested at *
  dsimp only
  unfold l at *
  omega

theorem clock_bound (i literals : ℕ) (d : Dimensions) (W : ℝ) :
    Request.Driver.cachedTime d i literals (d.fuel W) 15 + 9 ≤
      literals * Parameters.time d.size i + 165000000000 * workload d.n d.m d.K d.Y W := by
  have h := fuel_bound d W
  unfold Request.Driver.cachedTime Dimensions.size
  omega

/-- Uniform near-linear work. Accuracy Y contributes quadratically only
to the sampled output term and logarithmically to parameter arithmetic. -/
theorem near_linear : ∃ (r : ℕ) (code : Online.Flat.Program r) (D i literals : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), G.PositiveConnected → 1 < n →
      0 < K → 0 < ε → ε ≤ 1/2 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      ∃ T, Correct code (Parameters.width d.size D) T G K Y ε ∧
        Budget code (Parameters.width d.size D) (request G K Y) d.coins ∧
        T+9 ≤ literals * Parameters.time d.size i + 165000000000 * workload n m K Y (spread G) ∧
        draws n m K Y ≤ 48*levels (m+n) K*n*Y^2 := by
  obtain ⟨r,code,D,i,literals,ok⟩ := verified
  refine ⟨r,code,D,i,literals,?_⟩
  intro n m K Y G ε h hn hk he small inv
  obtain ⟨good,budget⟩ := ok G ε h hn hk he small inv
  exact ⟨_,good,budget,clock_bound i literals ⟨n,m,K,Y⟩ _,sample_count ..⟩

end GraphAlgorithms.Graph.Sparsification.Machine
