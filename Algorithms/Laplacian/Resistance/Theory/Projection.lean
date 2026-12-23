import Algorithms.Laplacian.Resistance.Theory.Basic
import Algorithms.Graph.Congestion.Theory.Distortion
import Algorithms.Graph.Basic.Theory.Approximation

/-!
# Measuring many effective resistances with one signed demand

The edge scale can be a lower approximation to the square root of conductance.
The exact projection identity holds for any scale and any solution. The
stability estimate needs only an upper bound on the squared scale.
-/
namespace GraphAlgorithms.Graph.Resistance
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m : ℕ} {G : Graph n m} {a : Vec m} {σ : Fin m → Bool} {x y : Vec n} {α : ℝ}

/-- One right-hand side formed from an edge vector of independent signs. -/
def signed (G : Graph n m) (a : Vec m) (σ : Fin m → Bool) : Vec n :=
  G.incidenceᵀ *ᵥ fun e => a e * SC.sg (σ e)

theorem signed_dot (G : Graph n m) (a : Vec m) (σ : Fin m → Bool) (x : Vec n) :
    x ⬝ᵥ signed G a σ = SC.proj (gradient G a x) σ := by
  rw [signed, dotProduct_mulVec, vecMul_transpose]
  refine sum_congr rfl fun e _ => ?_
  rw [incidence_apply, gradient]
  ring

theorem signed_sum (G : Graph n m) (a : Vec m) (σ : Fin m → Bool) :
    ∑ i, signed G a σ i = 0 := by
  simpa [dotProduct, SC.proj, gradient] using signed_dot G a σ (fun _ => 1)

theorem signed_solves (h : G.PositiveConnected) (hn : 0 < n)
    (a : Vec m) (σ : Fin m → Bool) :
    G.lap *ᵥ (pinv h hn *ᵥ signed G a σ) = signed G a σ :=
  (pinv_solution h hn (signed_sum G a σ)).1

theorem signed_drop (h : G.PositiveConnected) (u v : Fin n)
    (sol : G.lap *ᵥ x = signed G a σ) :
    x u - x v = SC.proj (gradient G a (voltage h u v)) σ := by
  rw [drop h u v, sol, signed_dot]

/-- For exact roots the solve returns a sign projection of each pair's
resistance feature, with no centering of the output required. -/
def demand (G : Graph n m) (σ : Fin m → Bool) : Vec n := signed G (roots G) σ

theorem projection (h : G.PositiveConnected) (u v : Fin n)
    (sol : G.lap *ᵥ x = demand G σ) :
    x u - x v = SC.proj (feature h u v) σ :=
  signed_drop h u v sol

theorem gradient_energy_le (upper : ∀ e, a e ^ 2 ≤ G.weight e) (x : Vec n) :
    SC.energy (gradient G a x) ≤ G.energy x := by
  rw [Graph.energy_eq]
  refine sum_le_sum fun e _ => ?_
  rw [gradient, mul_pow]
  exact mul_le_mul_of_nonneg_right (upper e) (sq_nonneg _)

theorem gradient_energy_ge {c : ℝ} (lower : ∀ e, c * G.weight e ≤ a e ^ 2) (x : Vec n) :
    c * G.energy x ≤ SC.energy (gradient G a x) := by
  rw [Graph.energy_eq, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [gradient, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lower e) (sq_nonneg _)

/-- Every sign row has energy at most m after the exact solve, uniformly
over all signs, even with loops, parallel edges and zero conductances. -/
theorem signed_energy_le (upper : ∀ e, a e ^ 2 ≤ G.weight e)
    (sol : G.lap *ᵥ x = signed G a σ) : G.energy x ≤ m := by
  have bound := Congestion.proj_bound (gradient G a x) σ
  rw [Fintype.card_fin, ← signed_dot, ← sol] at bound
  have h : G.energy x ^ 2 ≤ (m : ℝ) * G.energy x :=
    bound.trans (mul_le_mul_of_nonneg_left (gradient_energy_le upper x) (Nat.cast_nonneg _))
  nlinarith [G.energy_nonneg x]

/-- The energy accuracy contract of the Laplacian solver suffices to control
all pair projections simultaneously. No aspect ratio enters this bound. -/
theorem signed_error (h : G.PositiveConnected) (u v : Fin n)
    (upper : ∀ e, a e ^ 2 ≤ G.weight e) (sol : G.lap *ᵥ x = signed G a σ)
    (accurate : G.seminorm (y-x) ≤ α * G.seminorm x) :
    (y u - y v - SC.proj (gradient G a (voltage h u v)) σ)^2 ≤
      α^2 * m * value h u v := by
  have err := pow_le_pow_left₀ (show 0 ≤ G.seminorm (y-x) from Real.sqrt_nonneg _) accurate 2
  rw [mul_pow, seminorm_sq, seminorm_sq] at err
  rw [← signed_drop h u v sol, show y u - y v - (x u - x v) =
    (y-x) u - (y-x) v by simp only [Pi.sub_apply]; ring, mul_comm _ (value h u v)]
  exact (drop_sq_le h u v _).trans (mul_le_mul_of_nonneg_left
    (err.trans (mul_le_mul_of_nonneg_left (signed_energy_le upper sol) (sq_nonneg _)))
    (value_nonneg h u v))

theorem relative_error (h : G.PositiveConnected) (u v : Fin n)
    (upper : ∀ e, a e ^ 2 ≤ G.weight e) (accurate : G.Relative (signed G a σ) y α) :
    (y u - y v - SC.proj (gradient G a (voltage h u v)) σ)^2 ≤
      α^2 * m * value h u v :=
  signed_error h u v upper (signed_solves h (Fin.pos u) a σ)
    (accurate _ (signed_solves h (Fin.pos u) a σ))

end
end GraphAlgorithms.Graph.Resistance
