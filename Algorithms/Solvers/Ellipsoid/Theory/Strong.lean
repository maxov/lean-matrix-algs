module

public import Algorithms.Solvers.Ellipsoid.Theory.Objective
public import Algorithms.Solvers.Ellipsoid.Theory.Contracts
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact feasibility with additive objective error. The feasible ball
is used only in the analysis and the optimum may be unattained. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d b : ℕ} {p : Fin d → ℚ} {oracle : Oracle d} {K : (Fin d → ℝ) → Prop}
    {ε α r P : ℝ} {R : ℚ} {v : Fin d → ℝ}

private theorem interpolate (x y : Fin d → ℝ) (h : Inner K r v)
    (ap : 0 < α)
    (dist : (y - ((1-α) • x + α • v)) ⬝ᵥ (y - ((1-α) • x + α • v)) ≤ (α*r)^2) :
    ∃ u, K u ∧ y = (1-α) • x + α • u := by
  let w := y - ((1-α) • x + α • v)
  refine ⟨v + α⁻¹ • w,h _ ?_,?_⟩
  · rw [add_sub_cancel_left,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      inv_mul_le_iff₀ ap,inv_mul_le_iff₀ ap,←mul_assoc,←sq,←mul_pow]
    exact dist
  · rw [smul_add,smul_inv_smul₀ ap.ne',←add_assoc,add_comm _ w,sub_add_cancel]

/-- Any bound ε on α times the objective spread suffices. Oracle cuts
need only be central on K, with acceptance implying exact feasibility. -/
theorem optimize_spread (hd : 0 < d) (pos : 0 < R)
    (conv : Convex ℝ {x | K x}) (outer : OuterBound K R)
    (sep : Separates oracle K) (accept : ∀ z, oracle z = none → K (embed z))
    (ball : Inner K r v) (rp : 0 < r) (ap : 0 < α) (small : α ≤ 1)
    (scale : (R:ℝ) ≤ 2^b * (α*r))
    (loss : ∀ x, K x → ∀ u, K u → α * (embed p ⬝ᵥ x - embed p ⬝ᵥ u) ≤ ε) :
    ∃ z, optimize oracle p R (iterations d b) = some z ∧ K (embed z) ∧
      ∀ x, K x → embed p ⬝ᵥ x ≤ embed p ⬝ᵥ embed z + ε := by
  have find (x : Fin d → ℝ) (hx : K x) :
      ∃ z, optimize oracle p R (iterations d b) = some z ∧
        embed p ⬝ᵥ x - ε ≤ embed p ⬝ᵥ embed z := by
    apply optimize_robust hd pos (mul_pos ap rp) scale sep p (v := (1-α) • x + α • v)
    intro y hy
    obtain ⟨u,hu,rfl⟩ := interpolate x y ball ap hy
    have ky := conv hx hu (sub_nonneg.mpr small) ap.le (sub_add_cancel _ _)
    refine ⟨ky,outer _ ky,?_⟩
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    linarith only [loss x hx u hu]
  obtain ⟨z,hz,_⟩ := find v ball.mem
  refine ⟨z,hz,accept z (optimize_sound hz),fun x hx => ?_⟩
  obtain ⟨w,hw,le⟩ := find x hx
  rw [hz] at hw
  cases hw
  linarith only [le]

/-- Explicit accuracy schedule using the Euclidean length of the
objective. No feasible point or inner center is needed by the program. -/
theorem optimize_strong (hd : 0 < d) (pos : 0 < R)
    (conv : Convex ℝ {x | K x}) (outer : OuterBound K R)
    (sep : Separates oracle K) (accept : ∀ z, oracle z = none → K (embed z))
    (ball : Inner K r v) (rp : 0 < r) (ap : 0 < α) (small : α ≤ 1)
    (scale : (R:ℝ) ≤ 2^b * (α*r))
    (pp : 0 ≤ P) (objective : embed p ⬝ᵥ embed p ≤ P^2) (loss : 2*α*P*R ≤ ε) :
    ∃ z, optimize oracle p R (iterations d b) = some z ∧ K (embed z) ∧
      ∀ x, K x → embed p ⬝ᵥ x ≤ embed p ⬝ᵥ embed z + ε := by
  apply optimize_spread hd pos conv outer sep accept ball rp ap small scale
  intro x hx u hu
  have nonneg := Rat.cast_nonneg (K := ℝ) |>.mpr pos.le
  have le := (abs_le.mp (dot_bound pp nonneg objective (outer _ hx))).2
  have ge := (abs_le.mp (dot_bound pp nonneg objective (outer _ hu))).1
  nlinarith [mul_le_mul_of_nonneg_left le ap.le,mul_le_mul_of_nonneg_left ge ap.le]

end MatrixAlgorithms.Ellipsoid
