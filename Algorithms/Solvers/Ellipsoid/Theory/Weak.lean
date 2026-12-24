module

public import Algorithms.Solvers.Ellipsoid.Theory.Forward
public import Algorithms.Solvers.Ellipsoid.Theory.Reverse
public import Algorithms.Solvers.Ellipsoid.Theory.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Complete weak oracle transformations with rational input radii and
tolerances. No interior point or positive inradius is an input. Neither
the objective nor the separation query has a prescribed norm bound. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ} {K : (Fin d → ℝ) → Prop} {o : Oracle d} {R ε : ℚ}

/-- The one-norm of the query objective bounds its Euclidean norm. -/
def sumAbs (p : Fin d → ℚ) := ∑ i, |p i|

theorem sumAbs_nonneg (p : Fin d → ℚ) : 0 ≤ sumAbs p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sumAbs_bound (p : Fin d → ℚ) : embed p ⬝ᵥ embed p ≤ (sumAbs p : ℝ)^2 := by
  rw [← embed_dot, ← Rat.cast_pow]
  apply Rat.cast_le.mpr
  simpa only [sumAbs, dotProduct, ← sq, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |p i|)
      (fun _ _ => abs_nonneg _)

/-- This is the exact dimension restriction needed by the unit-normal
contract. An empty set in dimension zero admits no valid answer. -/
theorem WeakSeparation.dim_or_nonempty {δ : ℝ} (h : WeakSeparation o K δ) :
    0 < d ∨ ∃ x, K x := by
  have hz := h 0
  cases eq : o 0 with
  | none =>
    rw [eq] at hz
    obtain ⟨x,hx,_⟩ := hz
    exact Or.inr ⟨x,hx⟩
  | some a =>
    rw [eq] at hz
    obtain ⟨_,i,_⟩ := hz.1
    exact Or.inl (Nat.zero_le i.val |>.trans_lt i.isLt)

/-- Recalculate the budget for each objective. Expanding the outer radius
to at least ε gives a positive search radius even for a singleton at zero. -/
def weakOptimize (sep : Oracle d) (R ε : ℚ) : Oracle d := fun p =>
  let B := max |R| ε
  let ρ := ε / (2 + sumAbs p)
  optimize sep p B (if d = 0 then 1 else iterations d (scaleBits B ρ))

/-- A separator at ε/4 suffices simultaneously for all rational objectives.
The set may be empty, lower-dimensional or nonconvex. -/
theorem weakOptimize_spec (ep : 0 < ε) (outer : OuterBound K R)
    (sep : WeakSeparation o K ((ε/4 : ℚ) : ℝ)) :
    WeakOptimization (weakOptimize o R ε) K ε := by
  intro p
  by_cases hd : d = 0
  · subst d
    have h := sep 0
    cases eq : o 0 with
    | some a =>
      rw [eq] at h
      obtain ⟨_,i,_⟩ := h.1
      exact Fin.elim0 i
    | none =>
      rw [eq] at h
      simp only [weakOptimize, ite_true, optimize, optimizeFrom, initial, eq, improve, WeakMaximum]
      refine ⟨Near.enlarge h (by positivity) ?_, fun x _ => ?_⟩
      · push_cast
        linarith [Rat.cast_pos (K := ℝ) |>.mpr ep]
      · rw [Subsingleton.elim x (embed 0)]
        exact le_add_of_nonneg_right (Rat.cast_pos.mpr ep).le
  let B := max |R| ε
  have bp : 0 < B := ep.trans_le (le_max_right _ _)
  have cover : OuterBound K B := by
    intro x hx
    have le : |(R:ℝ)| ≤ (B:ℝ) := by exact_mod_cast (show |R| ≤ B from le_max_left _ _)
    exact (outer x hx).trans ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) le 2))
  let P := sumAbs p
  let ρ := ε / (2 + P)
  have pp : 0 ≤ P := sumAbs_nonneg p
  have den : 0 < 2 + P := by positivity
  have rp : 0 < ρ := div_pos ep den
  have eq : ρ * (2 + P) = ε := div_mul_cancel₀ _ den.ne'
  have reserve : 2 * (ε / 4) + ρ ≤ ε := by linarith [mul_nonneg rp.le pp]
  have loss : P * ρ ≤ ε := by linarith
  simp only [weakOptimize, ite_eq_right hd]
  exact optimize_weak (Nat.pos_of_ne_zero hd) bp (Rat.cast_pos.mpr rp)
    (scaleBits_spec B ρ rp) cover sep (by positivity) (by exact_mod_cast reserve)
    (Rat.cast_nonneg.mpr pp) (sumAbs_bound p) (by exact_mod_cast loss)

/-- One optimizer precision and one fixed query budget serve all points. -/
def weakSeparate (opt : Oracle d) (R ε : ℚ) : Oracle d :=
  separate opt (ε/6) (iterations d (scaleBits (4*(|R|+ε)) ε))

theorem weakSeparate_spec (dim : 0 < d ∨ ∃ x, K x) (ep : 0 < ε)
    (conv : Convex ℝ {x | K x}) (outer : OuterBound K R)
    (opt : WeakOptimization o K ((ε/6 : ℚ) : ℝ)) :
    WeakSeparation (weakSeparate o R ε) K ε := by
  by_cases hd : d = 0
  · subst d
    obtain ⟨x,hx⟩ := dim.resolve_left (by simp)
    intro y
    simp only [weakSeparate, separate, iterations, mul_zero, zero_mul, solve, run, Option.map_none]
    exact ⟨x,hx,by rw [Subsingleton.elim (embed y) x, sub_self, zero_dotProduct]; exact sq_nonneg _⟩
  have cover : OuterBound K |(R : ℝ)| := by simpa [OuterBound] using outer
  apply separate_sixth (Nat.pos_of_ne_zero hd) (abs_nonneg _) conv cover ep opt
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_abs, Rat.cast_ofNat] using
    scaleBits_spec (4*(|R|+ε)) ε ep

end MatrixAlgorithms.Ellipsoid
