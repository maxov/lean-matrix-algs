import Algorithms.Solvers.SDP.Theory.Find
import Algorithms.Solvers.Ellipsoid.Theory.Strong

/-! Linear optimization over rational affine matrix inequalities.
Only bounds on the outer and inner Euclidean radii are supplied.
A real interior witness need not be computed or encoded. -/
namespace MatrixAlgorithms.SDP.System
open Ellipsoid
variable {d : ℕ} {L : System d} {B ρ ε r : ℚ} {c z : Fin d → ℚ}

def maximize (L : System d) (c : Fin d → ℚ) (B ρ ε : ℚ) : Option (Fin d → ℚ) :=
  let P := ((d:ℚ)+1) * Ellipsoid.maximum c
  let α := ε / (ε + 2*B*P)
  let b := scaleBits B (α*ρ)
  optimize (oracle L) c B (if d = 0 then 1 else iterations d b)

theorem maximize_sound (h : maximize L c B ρ ε = some z) :
    Feasible L (embed z) := (accepted L z).mp (optimize_sound h)

theorem feasible_convex (L : System d) : Convex ℝ {x | Feasible L x} := by
  intro x hx y hy a b ha hb sum A hA
  have h := ((A.pencil.margin_zero).mpr (hx A hA)).mix
    ((A.pencil.margin_zero).mpr (hy A hA)) ha hb sum
  simpa only [mul_zero,add_zero,Pencil.margin_zero] using h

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

theorem maximize_complete (L : System d) (c : Fin d → ℚ) (bp : 0 < B)
    (rp : 0 < ρ) (ep : 0 < ε) (outer : OuterBound (Feasible L) B)
    {v : Fin d → ℝ} (inside : Inner (Feasible L) ρ v) :
    ∃ z, maximize L c B ρ ε = some z ∧ Feasible L (embed z) ∧
      ∀ x, Feasible L x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed z + ε := by
  by_cases hd : d = 0
  · subst d
    have ok : Feasible L (embed 0) := by rw [Subsingleton.elim (embed 0) v]; exact inside.mem
    have start := (accepted L 0).mpr ok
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
  refine optimize_strong (Nat.pos_of_ne_zero hd) bp (feasible_convex L) outer (separates L)
    (fun z => (accepted L z).mp) inside (Rat.cast_pos.mpr rp) (Rat.cast_pos.mpr ap)
    (by exact_mod_cast le) scale (Rat.cast_nonneg.mpr pp) (objective_bound c) ?_
  simpa only [Rat.cast_mul,Rat.cast_ofNat] using Rat.cast_le (K := ℝ) |>.mpr loss

theorem maximize_margin (L : System d) (c : Fin d → ℚ) (bp : 0 < B)
    (rp : 0 < r) (ep : 0 < ε) (outer : OuterBound (Feasible L) B)
    {v : Fin d → ℝ} (inside : Margin L r v) :
    ∃ z, maximize L c B (r/weight L) ε = some z ∧ Feasible L (embed z) ∧
      ∀ x, Feasible L x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed z + ε := by
  apply maximize_complete L c bp (div_pos rp (weight_pos L)) ep outer (v := v)
  intro x hx
  exact inside.ball (Rat.cast_pos.mpr rp) (by simpa using hx)

end MatrixAlgorithms.SDP.System
