import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

/-!
## Curvature of the scale and reciprocal terms

These results apply to the quadratic trial in the stored coordinates. They
require derivative information near zero only for the selected smooth model.
-/

open Filter Topology
namespace MatrixDiscrepancy

noncomputable def trialMass (r h u : ℝ) := r * h^2 + 4 * u^2 / r

noncomputable def trialScale (r h u t : ℝ) := r + t * u - t^2 / 24 * trialMass r h u

/-- Derivative of the quadratic scale path at every parameter value. -/
theorem trialScale_deriv (r h u t : ℝ) :
    HasDerivAt (trialScale r h u) (u - t / 12 * trialMass r h u) t := by
  have ht := hasDerivAt_id' t
  have h1 := ((ht.mul_const u).const_add r).fun_sub
    (((ht.fun_pow 2).div_const 24).mul_const (trialMass r h u))
  norm_num at h1
  unfold trialScale
  convert h1 using 1; ring

private structure Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  value : f 0 = a
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) c 0
  near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t

namespace Jet

variable {f g : ℝ → ℝ} {a b c x y z : ℝ}

private theorem const (a : ℝ) : Jet (fun _ => a) a 0 0 where
  value := rfl
  first := hasDerivAt_const 0 a
  second := by simp; exact hasDerivAt_const _ _
  near := Eventually.of_forall fun t => (hasDerivAt_const t a).differentiableAt

private theorem add (hf : Jet f a b c) (hg : Jet g x y z) :
    Jet (fun t => f t + g t) (a + x) (b + y) (c + z) where
  value := congrArg₂ (· + ·) hf.value hg.value
  first := hf.first.fun_add hg.first
  second := by
    apply (hf.second.fun_add hg.second).congr_of_eventuallyEq
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_add hu.hasDerivAt).deriv
  near := by
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_add hu.hasDerivAt).differentiableAt

private theorem sub (hf : Jet f a b c) (hg : Jet g x y z) :
    Jet (fun t => f t - g t) (a - x) (b - y) (c - z) where
  value := congrArg₂ (· - ·) hf.value hg.value
  first := hf.first.fun_sub hg.first
  second := by
    apply (hf.second.fun_sub hg.second).congr_of_eventuallyEq
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_sub hu.hasDerivAt).deriv
  near := by
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_sub hu.hasDerivAt).differentiableAt

private theorem mul (hf : Jet f a b c) (hg : Jet g x y z) :
    Jet (fun t => f t * g t) (a * x) (b * x + a * y) (c * x + b * y + (b * y + a * z)) where
  value := congrArg₂ (· * ·) hf.value hg.value
  first := by simpa only [hf.value, hg.value] using hf.first.fun_mul hg.first
  second := by
    have h := (hf.second.fun_mul hg.first).fun_add (hf.first.fun_mul hg.second)
    rw [hf.value, hg.value, hf.first.deriv, hg.first.deriv] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_mul hu.hasDerivAt).deriv
  near := by
    filter_upwards [hf.near, hg.near] with t ht hu
    exact (ht.hasDerivAt.fun_mul hu.hasDerivAt).differentiableAt

private theorem sq (hf : Jet f a b c) :
    Jet (fun t => f t ^ 2) (a ^ 2) (2 * a * b) (2 * (a * c + b ^ 2)) := by
  simp only [pow_two]
  convert hf.mul hf using 1 <;> ring

private theorem inv (hf : Jet f a b c) (ha : a ≠ 0) :
    Jet (fun t => (f t)⁻¹) a⁻¹ (-b / a ^ 2)
      ((-c * a ^ 2 - -b * (2 * a * b)) / (a ^ 2) ^ 2) := by
  have h0 : f 0 ≠ 0 := hf.value ▸ ha
  have hne := hf.first.continuousAt.eventually_ne h0
  refine ⟨congrArg Inv.inv hf.value, ?_, ?_, ?_⟩
  · simpa only [hf.value,neg_div] using! hf.first.inv h0
  · have h := hf.second.neg.div hf.sq.first (pow_ne_zero 2 h0)
    simp only [Pi.neg_apply, hf.value, hf.first.deriv] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.near, hne] with t ht hn
    exact (ht.hasDerivAt.inv hn).deriv
  · filter_upwards [hf.near, hne] with t ht hn
    exact (ht.hasDerivAt.inv hn).differentiableAt

private theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} {a b c : ι → ℝ}
    (h : ∀ i, Jet (f i) (a i) (b i) (c i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, a i) (∑ i, b i) (∑ i, c i) := by
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => ∑ i, f i t) (∑ i, deriv (f i) t) t := by
    filter_upwards [eventually_all.mpr (fun i => (h i).near)] with t ht
    exact HasDerivAt.fun_sum fun i _ => (ht i).hasDerivAt
  refine ⟨Finset.sum_congr rfl (fun i _ => (h i).value),
    HasDerivAt.fun_sum (fun i _ => (h i).first), ?_, hd.mono fun _ h => h.differentiableAt⟩
  have h2 : HasDerivAt (fun t => ∑ i, deriv (f i) t) (∑ i, c i) 0 :=
    HasDerivAt.fun_sum fun i _ => (h i).second
  exact h2.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)

end Jet

private theorem trialScale_jet (r h u : ℝ) :
    Jet (trialScale r h u) r u (-(trialMass r h u) / 12) where
  value := by simp [trialScale]
  first := by simpa using trialScale_deriv r h u 0
  second := by
    have h1 := ((((hasDerivAt_id' (0:ℝ)).div_const 12).mul_const
      (trialMass r h u)).const_sub u)
    rw [show -(1 / 12 * trialMass r h u) = -(trialMass r h u) / 12 by ring] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => (trialScale_deriv r h u t).deriv)
  near := Eventually.of_forall fun t => (trialScale_deriv r h u t).differentiableAt

/-- The second derivative of the scale reserve b is a sum of squares with
nonnegative coefficients on the cube. This explicit expression avoids
dividing by u, h or x at the point where tangency is imposed. -/
private theorem reserve_jet (x r h u : ℝ) (hx : |x| ≤ 1) (hr : 0 < r) :
    ∃ a : ℝ, 0 ≤ a ∧
    Jet (fun t => trialScale r h u t ^ 2 / (4 - (x + t * h) ^ 2))
      (r ^ 2 / (4 - x ^ 2))
      (2 * r / (4 - x ^ 2) * u + 2 * x * r ^ 2 / (4 - x ^ 2) ^ 2 * h) a := by
  have hx2 : x ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa [sq_abs] using this
  have hx4 : x ^ 4 ≤ 1 := by
    have := pow_le_pow_left₀ (sq_nonneg x) hx2 2
    simpa [← pow_mul] using this
  have ha : 0 < 4 - x ^ 2 := by linarith
  have hcoef : 0 ≤ 32 - 28 * x ^ 2 - x ^ 4 := by linarith
  let acc := ((2 * u * (4 - x ^ 2) + 6 * x * h * r)^2 / 3 +
    (r * h)^2 * (32 - 28 * x ^ 2 - x ^ 4) / 6) / (4 - x ^ 2)^3
  refine ⟨acc, by unfold acc; positivity, ?_⟩
  have hlin : Jet (fun t => x + t * h) x h 0 := by
    have hd (t : ℝ) : HasDerivAt (fun y : ℝ => x + y * h) h t := by
      simpa using ((hasDerivAt_id' t).mul_const h).const_add x
    refine ⟨by simp, hd 0, ?_, Eventually.of_forall fun t => (hd t).differentiableAt⟩
    exact (hasDerivAt_const 0 h).congr_of_eventuallyEq (Eventually.of_forall fun t => (hd t).deriv)
  have hden := ((Jet.const 4).sub hlin.sq).inv ha.ne'
  have he := (trialScale_jet r h u).sq.mul hden
  simp only [div_eq_mul_inv] at he ⊢
  convert he using 1
  · ring
  · unfold acc trialMass
    field_simp
    ring

private theorem no_min {f : ℝ → ℝ} {a b c : ℝ} (hf : Jet f a b c) (hc : c < 0) :
    ¬ IsLocalMin f 0 := by
  intro hmin
  have hmax := isLocalMax_of_deriv_deriv_neg (hf.second.deriv ▸ hc)
    hmin.deriv_eq_zero hf.first.continuousAt
  have he : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => f 0) := by
    filter_upwards [hmin, hmax] with t hl hu
    exact le_antisymm hu hl
  have he2 := he.deriv.deriv_eq
  rw [hf.second.deriv] at he2
  simp at he2
  exact hc.ne he2

private theorem local_jet (x r h u : ℝ) (f : ℝ → ℝ) (df ddf : ℝ)
    (hx : |x| ≤ 1) (hr : 0 < r) (hg : 0 < r ^ 2 / (4 - x ^ 2) - 25 * (1 + f 0))
    (ht : 25 * df = 2 * r / (4 - x ^ 2) * u + 2 * x * r ^ 2 / (4 - x ^ 2) ^ 2 * h)
    (hf : HasDerivAt f df 0) (hdf : HasDerivAt (deriv f) ddf 0)
    (hf' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t) :
    ∃ a b c : ℝ,
      Jet (fun t => trialScale r h u t +
        (trialScale r h u t ^ 2 / (4 - (x + t * h) ^ 2) - 25 * (1 + f t))⁻¹) a b c ∧
      c ≤ 25 * ddf / (r ^ 2 / (4 - x ^ 2) - 25 * (1 + f 0)) ^ 2 -
        trialMass r h u / 12 := by
  obtain ⟨a, ha, hb⟩ := reserve_jet x r h u hx hr
  have hfj : Jet f (f 0) df ddf := ⟨rfl, hf, hdf, hf'⟩
  have hj := hb.sub ((Jet.const 25).mul ((Jet.const 1).add hfj))
  simp only [zero_add, zero_mul, add_zero, ← ht, sub_self] at hj
  have step := (trialScale_jet r h u).add (hj.inv hg.ne')
  refine ⟨_, _, _, step, ?_⟩
  let g := r ^ 2 / (4 - x ^ 2) - 25 * (1 + f 0)
  have hpos : 0 < g := hg
  change -trialMass r h u / 12 + (-(a - 25 * ddf) * g ^ 2 - -0 * (2 * g * 0)) /
    (g ^ 2) ^ 2 ≤ 25 * ddf / g ^ 2 - trialMass r h u / 12
  field_simp
  linarith only [mul_nonneg ha hpos.le]

/-- Tangency cancels all reciprocal terms in the first derivative. -/
theorem barrier_first {ι : Type} [Fintype ι] (x r h u : ι → ℝ) (f : ι → ℝ → ℝ)
    (df ddf : ι → ℝ) (F : ℝ → ℝ) (ddF : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 < r i)
    (hg : ∀ i, 0 < r i ^ 2 / (4 - x i ^ 2) - 25 * (1 + f i 0))
    (ht : ∀ i, 25 * df i = 2 * r i / (4 - x i ^ 2) * u i +
      2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i)
    (hf : ∀ i, HasDerivAt (f i) (df i) 0)
    (hdf : ∀ i, HasDerivAt (deriv (f i)) (ddf i) 0)
    (hf' : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f i) t)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t)
    (hdF : HasDerivAt (deriv F) ddF 0) :
    deriv (fun t => F t + ∑ i, (trialScale (r i) (h i) (u i) t +
      (trialScale (r i) (h i) (u i) t ^ 2 / (4 - (x i + t * h i)^2) -
        25 * (1 + f i t))⁻¹)) 0 = deriv F 0 + ∑ i, u i := by
  have jt (i : ι) :
      ∃ a c : ℝ, Jet (fun t => trialScale (r i) (h i) (u i) t +
        (trialScale (r i) (h i) (u i) t ^ 2 / (4 - (x i + t * h i) ^ 2) -
          25 * (1 + f i t))⁻¹) a (u i) c := by
    obtain ⟨_, _, hb⟩ := reserve_jet (x i) (r i) (h i) (u i) (hx i) (hr i)
    have hfj : Jet (f i) (f i 0) (df i) (ddf i) := ⟨rfl, hf i, hdf i, hf' i⟩
    have hj := hb.sub ((Jet.const 25).mul ((Jet.const 1).add hfj))
    simp only [zero_add, zero_mul, add_zero, ← ht i, sub_self] at hj
    have step := (trialScale_jet (r i) (h i) (u i)).add (hj.inv (hg i).ne')
    simp only [neg_zero, zero_div, add_zero] at step
    exact ⟨_, _, step⟩
  choose a c hj using jt
  have jF : Jet F (F 0) (deriv F 0) ddF := ⟨rfl, hF.self_of_nhds.hasDerivAt, hdF, hF⟩
  exact (jF.add (Jet.sum hj)).first.deriv

/-- The second derivative estimate before imposing strict negativity. -/
theorem barrier_second_le {ι : Type} [Fintype ι] (x r h u : ι → ℝ) (f : ι → ℝ → ℝ)
    (df ddf : ι → ℝ) (F : ℝ → ℝ) (ddF : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 < r i)
    (hg : ∀ i, 0 < r i ^ 2 / (4 - x i ^ 2) - 25 * (1 + f i 0))
    (ht : ∀ i, 25 * df i = 2 * r i / (4 - x i ^ 2) * u i +
      2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i)
    (hf : ∀ i, HasDerivAt (f i) (df i) 0)
    (hdf : ∀ i, HasDerivAt (deriv (f i)) (ddf i) 0)
    (hf' : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f i) t)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t)
    (hdF : HasDerivAt (deriv F) ddF 0) :
    deriv (deriv (fun t => F t + ∑ i, (trialScale (r i) (h i) (u i) t +
      (trialScale (r i) (h i) (u i) t ^ 2 / (4 - (x i + t * h i)^2) -
        25 * (1 + f i t))⁻¹))) 0 ≤
      ddF + ∑ i, (25 * ddf i / (r i ^ 2 / (4 - x i ^ 2) - 25 * (1 + f i 0)) ^ 2 -
      trialMass (r i) (h i) (u i) / 12) := by
  have jF : Jet F (F 0) (deriv F 0) ddF := ⟨rfl, hF.self_of_nhds.hasDerivAt, hdF, hF⟩
  choose a b c hj hc using fun i => local_jet (x i) (r i) (h i) (u i) (f i) (df i) (ddf i)
    (hx i) (hr i) (hg i) (ht i) (hf i) (hdf i) (hf' i)
  exact (jF.add (Jet.sum hj)).second.deriv.trans_le
    (add_le_add_right (Finset.sum_le_sum fun i _ => hc i) _)

/-- The quadratic scale correction forces descent along some orientation
whenever the chosen direction is tangent to all slacks and the weighted
matrix curvature is sufficiently small. This is a statement about actual
one-variable functions and the absence of a local minimum at the origin. -/
theorem barrier_descent {ι : Type} [Fintype ι] (x r h u : ι → ℝ) (f : ι → ℝ → ℝ)
    (df ddf : ι → ℝ) (F : ℝ → ℝ) (ddF : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, 0 < r i)
    (hg : ∀ i, 0 < r i ^ 2 / (4 - x i ^ 2) - 25 * (1 + f i 0))
    (ht : ∀ i, 25 * df i = 2 * r i / (4 - x i ^ 2) * u i +
      2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i)
    (hf : ∀ i, HasDerivAt (f i) (df i) 0)
    (hdf : ∀ i, HasDerivAt (deriv (f i)) (ddf i) 0)
    (hf' : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f i) t)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t)
    (hdF : HasDerivAt (deriv F) ddF 0)
    (hneg : ddF + ∑ i, (25 * ddf i / (r i ^ 2 / (4 - x i ^ 2) - 25 * (1 + f i 0)) ^ 2 -
      trialMass (r i) (h i) (u i) / 12) < 0) :
    ¬ IsLocalMin (fun t => F t + ∑ i, (trialScale (r i) (h i) (u i) t +
      (trialScale (r i) (h i) (u i) t ^ 2 / (4 - (x i + t * h i)^2) -
        25 * (1 + f i t))⁻¹)) 0 := by
  have jF : Jet F (F 0) (deriv F 0) ddF := ⟨rfl, hF.self_of_nhds.hasDerivAt, hdF, hF⟩
  choose a b c hj hc using fun i => local_jet (x i) (r i) (h i) (u i) (f i) (df i) (ddf i)
    (hx i) (hr i) (hg i) (ht i) (hf i) (hdf i) (hf' i)
  apply no_min (jF.add (Jet.sum hj))
  exact lt_of_le_of_lt (add_le_add_right (Finset.sum_le_sum fun i _ => hc i) _) hneg

end MatrixDiscrepancy
