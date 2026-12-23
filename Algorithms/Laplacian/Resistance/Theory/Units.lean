import Algorithms.Graph.Basic.Theory.Units
import Algorithms.Laplacian.Resistance.Theory.Estimate
import Foundations.Approximation.RelativeRoot

/-!
# Scale-invariant resistance preprocessing

The graph normalization in the incidence library leaves edge leverage
unchanged. The dyadic square-root precision on that input depends only on
the ratio of positive edge weights and the requested tolerance.
-/
namespace GraphAlgorithms.Graph
open Matrix MatrixAlgorithms RAMLib.Approximation
noncomputable section
variable {n m : ℕ} {G : Graph n m}

theorem PositiveConnected.inUnits (h : G.PositiveConnected) : G.inUnits.PositiveConnected := by
  intro i j
  induction h i j with
  | rel a b edge =>
    obtain ⟨e,rfl,rfl,hp⟩ := edge
    exact .rel _ _ ⟨e,rfl,rfl,(G.inUnits_pos _).mpr hp⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ia ib => exact .trans _ _ _ ia ib

namespace Resistance

theorem value_of_solution (h : G.PositiveConnected) (u v : Fin n) {z : Vec n}
    (sol : G.lap *ᵥ z = unit u v) : value h u v = z u - z v := by
  rw [drop h u v z, sol, unit_drop]
  rfl

theorem value_inUnits (h : G.PositiveConnected) (u v : Fin n) :
    value h.inUnits u v = G.unitWeight * value h u v := by
  have sol : G.inUnits.lap *ᵥ (G.unitWeight • voltage h u v) = unit u v := by
    rw [inUnits_lap, mulVec_smul, voltage_solves, inv_smul_smul₀ G.unitWeight_pos.ne']
  rw [value_of_solution h.inUnits u v sol, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_sub]
  rfl

theorem leverage_inUnits (h : G.PositiveConnected) (e : Fin m) :
    G.inUnits.weight e * value h.inUnits (G.inUnits.src e) (G.inUnits.dst e) =
      G.weight e * value h (G.src e) (G.dst e) := by
  rw [value_inUnits, ← mul_assoc]
  exact congrArg (fun z => z * value h (G.src e) (G.dst e))
    (div_mul_cancel₀ _ G.unitWeight_pos.ne')

theorem rescale_estimate (h : G.PositiveConnected) (u v : Fin n) {r ε : ℝ}
    (accurate : |r - value h.inUnits u v| ≤ ε * value h.inUnits u v) :
    |r / G.unitWeight - value h u v| ≤ ε * value h u v := by
  rw [value_inUnits h] at accurate
  rw [div_sub' G.unitWeight_pos.ne', abs_div, abs_of_pos G.unitWeight_pos,
    div_le_iff₀ G.unitWeight_pos]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using accurate

/-- Each squared scale satisfies the interval required by estimate_scaled. -/
def coefficients (G : Graph n m) (ε : ℝ) : Vec m :=
  fun e => Root.relative (ε/8) (G.inUnits.weight e)

theorem coefficients_bound (G : Graph n m) {ε : ℝ} (he : 0 < ε) (e : Fin m) :
    (1-ε/8)*G.inUnits.weight e ≤ coefficients G ε e ^ 2 ∧
    coefficients G ε e ^ 2 ≤ G.inUnits.weight e :=
  ⟨Root.relative_lower (by positivity) (G.inUnits.nonneg e),
    Root.relative_upper _ (G.inUnits.nonneg e)⟩

theorem coefficient_bits {W ε : ℝ} (he : 0 < ε)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (e : Fin m) :
    Root.bits (ε/8) (G.inUnits.weight e) ≤ Nat.clog 2 ⌈32*W/ε⌉₊ := by
  rw [show 32*W/ε = 4*W/(ε/8) by ring]
  apply Root.bits_le (by positivity) (G.inUnits.nonneg e)
  intro pos
  have le : G.inUnits.weight e ≤ W := (div_le_iff₀ G.unitWeight_pos).mpr (ratio e)
  have one := G.inUnits_ge_one pos
  exact ⟨le, one_le_mul_of_one_le_of_one_le (one.trans le) one⟩

end Resistance
end
end GraphAlgorithms.Graph
