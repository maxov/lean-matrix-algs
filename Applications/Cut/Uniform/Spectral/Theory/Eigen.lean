import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.RealSpec

/-! Restrict the walk to centered vectors and apply Mathlib's Rayleigh theorem. -/

noncomputable section
namespace UniformCut.RealCut
open CutCertificate Spectral Voltages
open scoped RealInnerProductSpace

/-- A strict Rayleigh witness yields a unit eigenvector above the same threshold. -/
private theorem high_eigenvector {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {T : F →ₗ[ℝ] F} (sym : T.IsSymmetric) (x : F)
    (high : 3 * ⟪x, x⟫ < 4 * ⟪T x, x⟫) :
    ∃ (v : F) (ρ : ℝ), ⟪v, v⟫ = 1 ∧ 3 < 4 * ρ ∧ T v = ρ • v := by
  let := FiniteDimensional.proper_real F
  let A := sym.toSelfAdjoint.val
  have nx : x ≠ 0 := by rintro rfl; simp at high
  have above : 3 < 4 * A.rayleighQuotient x := by
    rw [ContinuousLinearMap.rayleighQuotient, ← mul_div_assoc,
      lt_div_iff₀ (pow_pos (norm_pos_iff.mpr nx) 2), ← real_inner_self_eq_norm_sq]
    exact high
  obtain ⟨u, hu, same⟩ : A.rayleighQuotient x ∈ A.rayleighQuotient '' Metric.sphere 0 1 := by
    rw [← A.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one]
    exact ⟨x, nx, rfl⟩
  obtain ⟨v, hv, mx⟩ := (isCompact_sphere (0 : F) 1).exists_isMaxOn ⟨u,hu⟩
    A.reApplyInnerSelf_continuous.continuousOn
  have nv : ‖v‖ = 1 := by simpa using hv
  refine ⟨v, A.rayleighQuotient v, by simp [nv], ?_, ?_⟩
  · rw [← same] at above
    refine above.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa [ContinuousLinearMap.rayleighQuotient, nv, show ‖u‖ = 1 by simpa using hu] using
      (show A.reApplyInnerSelf u ≤ A.reApplyInnerSelf v from mx hu)
  · apply sym.toSelfAdjoint.prop.eq_smul_self_of_isLocalExtrOn_real
    rw [nv]
    exact .inr mx.isLocalMaxOn

variable {V E : Type}
variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
    {w : E → ℝ} {P : V → V → ℝ}

private theorem symmetric (g : Graph vs es src dst) (mix : Resolvent es src dst w P)
    (x y : V → ℝ) :
    dot vs (applyP vs P x) y = dot vs (applyP vs P y) x := by
  have inv (z : V → ℝ) : system vs es src dst w (applyP vs P z) = z :=
    funext (fun i => (Network.solves vs es src dst w P g.ndV g.allV mix z i).symm)
  have h := self_adjoint vs es src dst w g.ndV g.allV (applyP vs P x) (applyP vs P y)
  rw [inv, inv, commute vs x] at h
  exact h.symm

/-- The coordinate-sum kernel is invariant because the walk preserves mass. -/
private theorem centered_eigenvector (g : Graph vs es src dst) (mix : Resolvent es src dst w P)
    (fail : ¬ Slow.Gap vs (applyP vs P)) :
    ∃ (v : V → ℝ) (ρ : ℝ), total vs v = 0 ∧ dot vs v v = 1 ∧ 3 < 4 * ρ ∧
      ∀ i, applyP vs P v i = ρ * v i := by
  let := Fintype.ofList vs g.allV
  have sum_eq (f : V → ℝ) : total vs f = ∑ i, f i := total_toFinset vs g.ndV f
  let C : Submodule ℝ (EuclideanSpace ℝ V) :=
    LinearMap.ker (∑ i : V, PiLp.projₗ 2 (fun _ => ℝ) i : EuclideanSpace ℝ V →ₗ[ℝ] ℝ)
  have mem (x : EuclideanSpace ℝ V) : x ∈ C ↔ total vs x.ofLp = 0 := by
    simp only [C, LinearMap.mem_ker, LinearMap.sum_apply, PiLp.projₗ_apply, sum_eq]
  let M := Matrix.toEuclideanLin (Matrix.of P)
  have act (x : EuclideanSpace ℝ V) : (M x).ofLp = applyP vs P x.ofLp := by
    funext i
    exact (sum_eq (fun j => P i j * x j)).symm
  have inv : ∀ x ∈ C, M x ∈ C := by
    intro x hx
    rw [mem, act, preserve_sum vs es src dst w P _ g.ndV g.allV mix]
    exact (mem x).mp hx
  let T : C →ₗ[ℝ] C := M.restrict inv
  have px (x : C) : (T x).val.ofLp = applyP vs P x.val.ofLp := act x.val
  have inner_eq (x y : C) : ⟪x, y⟫ = dot vs y.val.ofLp x.val.ofLp := by
    rw [C.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dot, sum_eq, star_trivial]
    rfl
  have sym : T.IsSymmetric := by
    intro x y
    rw [inner_eq, inner_eq, px, px, commute vs y.val.ofLp, symmetric g mix]
  unfold Slow.Gap at fail
  push Not at fail
  obtain ⟨x, ctr, bad⟩ := fail
  let z : C := ⟨WithLp.toLp 2 x, (mem _).mpr ctr⟩
  have high : 3 * ⟪z, z⟫ < 4 * ⟪T z, z⟫ := by
    rw [inner_eq, inner_eq, px]
    change 3 * dot vs x x < 4 * dot vs x (applyP vs P x)
    simp only [mul_sub, CutEntropy.total_sub] at bad
    unfold dot
    linarith only [bad]
  obtain ⟨v, ρ, norm, above, eig⟩ := high_eigenvector sym z high
  rw [inner_eq] at norm
  refine ⟨v.val.ofLp, ρ, (mem _).mp v.property, norm, above, ?_⟩
  rw [← px, eig]
  exact fun _ => rfl

/-- A gap violation provides a fixed unit vector before the Gaussian is drawn.
    No connectivity assumption is needed once the resolvent is available. -/
theorem slow_eigenvector (g : Graph vs es src dst) (mix : Resolvent es src dst w P)
    (fail : ¬ Slow.Gap vs (applyP vs P)) :
    ∃ (v : V → ℝ) (d : ℝ), total vs v = 0 ∧ dot vs v v = 1 ∧ 0 ≤ d ∧ 3*d ≤ 4 ∧
      ∀ i, system vs es src dst w v i = d * v i := by
  obtain ⟨v,ρ,cv,unit,high,eig⟩ := centered_eigenvector g mix fail
  have pos : 0 < ρ := by linarith
  refine ⟨v,ρ⁻¹,cv,unit,(inv_pos.mpr pos).le,?_,?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ pos]
    exact high.le
  · intro i
    have scaled : ρ * system vs es src dst w v i = system vs es src dst w (applyP vs P v) i := by
      unfold system
      rw [mul_add, ← total_scale, eig]
      congr 1
      apply congrArg (total vs)
      funext j
      rw [eig j]
      ring
    apply mul_left_cancel₀ pos.ne'
    rw [←mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
    exact scaled.trans (Network.solves vs es src dst w P g.ndV g.allV mix v i).symm

/-- A fixed, centered unit direction suffices to make a low-energy iterate
    and a concrete finite sweep witness available whenever the gap fails.
    Quantification over starts comes after the choice of the direction. -/
theorem noisy_sweep {lam load : E → ℝ} {x : Walk V E ℝ}
    (G : Graph vs es src dst) (hn : 2 ≤ vs.length)
    (valid : Valid vs es src dst (ell vs) lam load x)
    (fail : ¬ Slow.Gap vs (applyP vs x.P)) :
    ∃ v : V → ℝ, total vs v = 0 ∧ dot vs v v = 1 ∧
    ∀ (g r : ℕ → V → ℝ) (m : ℕ → ℝ) (τ : ℝ) (J : ℕ),
      0 ≤ τ →
      (∀ i, i ≤ J → total vs (g i) = 0) →
      (∀ i, i < J → ∀ u, system vs es src dst x.w (fun j => g (i+1) j + m i) u =
        g i u + r i u) →
      (∀ i, i < J → dot vs (r i) (r i) ≤ τ*τ) →
      2^J * Real.sqrt (dot vs (g 0) (g 0)) + 4^J * (4*τ) <
        3^J * |dot vs (g 0) v| →
      ∃ (i : ℕ) (u : ℝ) (b : Bool) (s : ℝ),
        let t := fun j => g (i+1) j - u
        i < J ∧ Sweep.Median vs t ∧ 0 ≤ s ∧ s ∈ (0 :: vs.map (fun j => Sweep.part b (t j))) ∧
        Sweep.Good vs es src dst x.c (factor vs) (Sweep.side b t s) := by
  obtain ⟨v,d,cv,unit,h₁,h₂,eig⟩ := slow_eigenvector G valid.equation fail
  have par := (bounds vs hn).1
  refine ⟨v,cv,unit,?_⟩
  intro g r m τ J tol center raw residual sep
  let n := fun i => Real.sqrt (dot vs (g i) (g i))
  have nn (i : ℕ) (_ : i ≤ J) : 0 ≤ n i ∧ dot vs (g i) (g i) = n i * n i :=
    ⟨Real.sqrt_nonneg _, (Real.mul_self_sqrt (square_nonneg vs (g i))).symm⟩
  rw [← mag_eq_abs] at sep
  exact (sweep_or_gap vs es src dst x.c x.w lam x.h x.alpha x.beta (factor vs) (ell vs)
    (applyP vs x.P) G.ndV G.allV (fun e => (valid.capPos e).le) valid.incidence valid.ratePos
    valid.occupation valid.rate valid.dominates par.apos par.ellpos.le par.factor
    g r m n τ J tol nn center raw residual
    (fun _ => ⟨v,d,unit,h₁,h₂,eig,sep⟩)).resolve_right fail

end UniformCut.RealCut
