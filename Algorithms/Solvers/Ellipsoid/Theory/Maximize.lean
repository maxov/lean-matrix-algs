module

public import Algorithms.Solvers.Ellipsoid.Theory.Strong
public import Algorithms.Solvers.Ellipsoid.Theory.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact-feasibility optimization with an automatic binary accuracy schedule.
Only the positive inner and outer radii are needed, not the interior center.
A zero-dimensional problem requires a single oracle call. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ} {K : (Fin d → ℝ) → Prop} {B ρ ε : ℚ}

def maximize (oracle : Oracle d) (c : Fin d → ℚ) (B ρ ε : ℚ) : Option (Fin d → ℚ) :=
  let P := ((d:ℚ)+1) * Ellipsoid.maximum c
  let α := ε / (ε + 2*B*P)
  let b := scaleBits B (α*ρ)
  optimize oracle c B (if d = 0 then 1 else iterations d b)

private theorem objective_bound (c : Fin d → ℚ) :
    embed c ⬝ᵥ embed c ≤ ((((d:ℚ)+1) * Ellipsoid.maximum c : ℚ):ℝ)^2 := by
  obtain ⟨_,le,_⟩ := maximum_spec c
  rw [←embed_dot,←Rat.cast_pow]
  apply Rat.cast_le.mpr
  calc
    _ ≤ ∑ _ : Fin d, Ellipsoid.maximum c ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [←sq,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le i) 2
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℚ) d]) (sq_nonneg _)

theorem maximize_complete (oracle : Oracle d) (c : Fin d → ℚ) (bp : 0 < B)
    (rp : 0 < ρ) (ep : 0 < ε) (conv : Convex ℝ {x | K x}) (outer : OuterBound K B)
    (sep : Separates oracle K) (accept : ∀ z, oracle z = none → K (embed z))
    {v : Fin d → ℝ} (inside : Inner K ρ v) :
    ∃ z, maximize oracle c B ρ ε = some z ∧ K (embed z) ∧
      ∀ x, K x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed z + ε := by
  by_cases hd : d = 0
  · subst d
    have ok : K (embed 0) := by rw [Subsingleton.elim (embed 0) v]; exact inside.mem
    have start : oracle 0 = none := by
      cases h : oracle 0 with
      | none => rfl
      | some a => exact ((sep 0 a h _ ok).1 (Subsingleton.elim a 0)).elim
    refine ⟨0,?_,ok,fun x _ => ?_⟩
    · simp only [maximize,ite_true,optimize,optimizeFrom,initial,start,improve]
    · rw [Subsingleton.elim x (embed 0)]
      exact le_add_of_nonneg_right (Rat.cast_nonneg.mpr ep.le)
  let P := ((d:ℚ)+1) * Ellipsoid.maximum c
  let α := ε / (ε + 2*B*P)
  have pp : 0 ≤ P := mul_nonneg (by positivity) (maximum_spec c).1
  have den : 0 < ε + 2*B*P := by positivity
  have ap : 0 < α := div_pos ep den
  have le : α ≤ 1 := (div_le_one den).mpr (le_add_of_nonneg_right (by positivity))
  have loss : 2*α*P*B ≤ ε := by
    have h : α*(ε+2*B*P) = ε := div_mul_cancel₀ _ den.ne'
    linarith only [h,mul_nonneg ap.le ep.le]
  have scale := scaleBits_spec B (α*ρ) (mul_pos ap rp)
  rw [Rat.cast_mul] at scale
  simp only [maximize,ite_eq_right hd]
  refine optimize_strong (Nat.pos_of_ne_zero hd) bp conv outer sep accept inside (Rat.cast_pos.mpr rp) (Rat.cast_pos.mpr ap)
    (by exact_mod_cast le) scale (Rat.cast_nonneg.mpr pp) (objective_bound c) ?_
  simpa only [Rat.cast_mul,Rat.cast_ofNat] using Rat.cast_le (K := ℝ) |>.mpr loss

end MatrixAlgorithms.Ellipsoid
