import Algorithms.Graph.Congestion.Theory.Projected

/-! Finite sign projections. Charge exceptional projections to a sum
of exponential moments over pairs, allowing the matching and deletion
to depend on the observed projection. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset SC
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem proj_bound (x : I → ℝ) (ε : I → Bool) :
    (proj x ε)^2 ≤ (Fintype.card I : ℝ) * energy x := by
  have eq (i) : (sg (ε i))^2 = 1 := by cases h : ε i <;> norm_num [sg]
  simpa only [proj,energy,eq,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => sg (ε i)) x

omit [DecidableEq I] in
theorem proj_diff (x y : I → ℝ) (ε : I → Bool) :
    proj x ε - proj y ε = proj (x-y) ε := by
  simp [proj,mul_sub,sum_sub_distrib]

def projection (X : V → I → ℝ) (ε : I → Bool) (u : V) := proj (X u) ε

def distortion (X : V → I → ℝ) (ε : I → Bool) :=
  ∑ u, ∑ v, Real.exp ((proj (X u - X v) ε)^2 / (4*energy (X u - X v)))

omit [DecidableEq I] in
theorem distortion_nn (X : V → I → ℝ) (ε : I → Bool) : 0 ≤ distortion X ε :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem distortion_av (X : V → I → ℝ) :
    av (distortion X) ≤ 2 * (Fintype.card V : ℝ)^2 := by
  have each (x : I → ℝ) :
      av (fun ε => Real.exp ((proj x ε)^2 / (4*energy x))) ≤ 2 := by
    rcases (energy_nn x).eq_or_lt with z|pos
    · simp [← z]
    have h := proj_exp x (energy x / 14) (by positivity) (by linarith)
    rwa [show 56 * (energy x / 14) = 4 * energy x by ring] at h
  unfold distortion
  simp_rw [av_sum]
  apply le_trans (b := ∑ _ : V, ∑ _ : V, (2:ℝ))
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ => each _
  simp [nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [DecidableEq I] in
theorem low_distortion (X : V → I → ℝ) (ε : I → Bool) (b : ℕ)
    (good : distortion X ε < 2^b) (u v : V) :
    (projection X ε u - projection X ε v)^2 ≤ 4*b*energy (X u - X v) := by
  let x := X u - X v
  rw [projection,projection,proj_diff]
  rcases (energy_nn x).eq_or_lt with z|pos
  · have h := proj_bound x ε
    change (proj x ε)^2 ≤ 4*b*energy x
    simpa [← z] using h
  have one : (2:ℝ)^b ≤ Real.exp b := by
    rw [← mul_one (b:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have le : Real.exp ((proj x ε)^2 / (4*energy x)) ≤ distortion X ε :=
    (single_le_sum (f := fun v => Real.exp ((proj (X u-X v) ε)^2 / (4*energy (X u-X v))))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ v)).trans
        (single_le_sum (f := fun u => ∑ v, Real.exp ((proj (X u-X v) ε)^2 /
          (4*energy (X u-X v)))) (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
            (mem_univ u))
  have z := (div_le_iff₀ (by positivity : 0 < 4*energy x)).mp
    (Real.exp_le_exp.mp (le.trans (good.le.trans one)))
  change (proj x ε)^2 ≤ 4*b*energy x
  linarith

theorem projected_av (w : V → ℝ) (X : V → I → ℝ) :
    av (fun ε => projected w w (projection X ε)) = scatter w w X X := by
  simp only [projected,projection,proj_diff,av_sum,av_mul,proj_sq,scatter]

variable {w r : V → ℝ} {K : V → V → ℝ} {X : V → I → ℝ} {p : V → ℝ} {c : ℝ}

omit [DecidableEq I] in
theorem projected_le (hw : ∀ u, 0 ≤ w u) (hr : ∀ u, 0 ≤ r u)
    (le : ∀ u v, (p u - p v)^2 ≤ c * energy (X u - X v)) :
    projected w r p ≤ c * scatter w r X X := by
  rw [projected,scatter,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (hw u)
  rw [mul_sum]
  exact sum_le_sum fun v _ => by
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (le u v) (hr v)

omit [DecidableEq I] in
theorem travel_le (hk : ∀ u v, 0 ≤ K u v)
    (le : ∀ u v, (p u - p v)^2 ≤ c * energy (X u - X v)) :
    travel K p ≤ c * movement K X := by
  rw [travel,movement,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  exact sum_le_sum fun v _ => by
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (le u v) (hk _ _)

end GraphAlgorithms.Congestion
