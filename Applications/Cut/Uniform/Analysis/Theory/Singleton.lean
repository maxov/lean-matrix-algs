/-
  A slower reference family requiring no congestion approximator.
  A singleton constraint bounds each coordinate of the demand by the
  corresponding weighted degree. Charge all these terms to a single
  edge of the target boundary using the clipped capacity ratio.
-/
import Applications.Cut.Uniform.Analysis.Theory.RealSpec
import Applications.Cut.Uniform.Routing.Theory.Basic

noncomputable section
namespace UniformCut.RealCut
open CutCertificate Sides

variable {V E : Type}

def singleton (vs : List V) (n : 2 ≤ vs.length) (v : V) : Side ℝ vs := by
  have h : (2:ℝ) ≤ count ℝ vs := by
    rw [count, count_list]
    exact_mod_cast n
  have one : count ℝ [v] = 1 := by simp [count, total]
  exact ⟨[v], by simp, by unfold bal; rw [one]; split <;> linarith⟩

def singletonK (vs : List V) (es : List E) : ℝ :=
  1 + 2 * (count ℝ es)^2 * (count ℝ vs)^7

theorem singletonK_ge (vs : List V) (es : List E) : 1 ≤ singletonK vs es := by
  have hn : 0 ≤ count ℝ vs := by rw [count, count_list]; positivity
  unfold singletonK
  exact le_add_of_nonneg_right (by positivity)

variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

/-- After clipping, singleton tests always suffice for polynomial quality.
    This gives an unconditional game with many more rounds. -/
theorem singleton_cover (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst)
    (cert : Clipping.Certificate vs es src dst u t F) (S : Side ℝ vs) :
    Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (singleton vs n i))
      (singletonK vs es) := by
  let c := Clipping.clip vs es t u
  have cp : ∀ e, 0 < c e := Clipping.positive cert
  have ne : vs ≠ [] := List.length_pos_iff.mp (by omega)
  have k : 0 ≤ singletonK vs es := le_trans zero_le_one (singletonK_ge vs es)
  apply Routing.homogeneous vs ne g.allV k
  intro d _ checks
  obtain ⟨e, he, crossing⟩ := Sides.crossing g conn S
  let C := cost es c src dst S.val
  have price : 0 < C := cost_pos g conn cp S
  have lower : c e ≤ C := by
    have bit : mag (Current.incidence src dst S.val e) = (1:ℝ) := by
      unfold Current.incidence Current.indicator mag
      split <;> split <;> split <;> grind
    let pay := fun j => mag (Current.incidence src dst S.val j) * c j
    have nn : ∀ j, 0 ≤ pay j := fun j => mul_nonneg (Current.mag_nonneg _) (cp j).le
    have h := CutCertificate.term_le_total es pay nn e he
    have eq : pay e = c e := by unfold pay; rw [bit, one_mul]
    rw [eq] at h
    exact h
  let L := 2 * count ℝ es * (count ℝ vs)^6 * c e
  have npos : 0 < count ℝ vs := lt_of_lt_of_le zero_lt_one (Clipping.vertices F)
  have mpos : 0 < count ℝ es := lt_of_lt_of_le zero_lt_one (Clipping.edges cert)
  have lp : 0 < L := by unfold L; have := cp e; positivity
  have degree (i : V) : mag (d i) ≤ L * count ℝ es := by
    let B := singleton vs n i
    have h := mul_le_mul_of_nonneg_left (checks i) (cost_pos g conn cp B).le
    rw [Routing.demand_eq g conn cp B d, mul_one] at h
    have eq : total B.val d = d i := by change d i + 0 = d i; rw [add_zero]
    rw [eq] at h
    refine h.trans ?_
    have bound (j : E) : mag (Current.incidence src dst B.val j) * c j ≤ L := by
      have bit : mag (Current.incidence src dst B.val j) ≤ (1:ℝ) := by
        unfold Current.incidence Current.indicator mag
        split <;> split <;> split <;> grind
      exact (mul_le_of_le_one_left (cp j).le bit).trans (Clipping.ratio cert j e)
    have est := total_mono es bound
    rw [total_const] at est
    exact est
  have size : count ℝ S.val ≤ count ℝ vs := by
    have h := bal_le_right ℝ vs S.val
    have p := S.property.2
    linarith
  apply (mul_le_mul_iff_right₀ price).mp
  rw [Routing.demand_eq g conn cp S d]
  have sum := (mag_total S.val d).trans (total_mono S.val degree)
  rw [total_const] at sum
  calc
    mag (total S.val d) ≤ L * count ℝ es * count ℝ S.val := sum
    _ ≤ L * count ℝ es * count ℝ vs := mul_le_mul_of_nonneg_left size (by positivity)
    _ = c e * (2 * (count ℝ es)^2 * (count ℝ vs)^7) := by unfold L; ring
    _ ≤ c e * singletonK vs es := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (cp e).le
    _ ≤ C * singletonK vs es := mul_le_mul_of_nonneg_right lower k

end UniformCut.RealCut
