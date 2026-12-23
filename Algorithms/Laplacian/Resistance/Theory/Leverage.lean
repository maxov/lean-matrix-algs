import Algorithms.Laplacian.Resistance.Theory.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Edge leverage and the projector onto weighted voltage gradients

The frame of resistance features is contractive on the edge space and
isometric on gradients. Its squared row norms are the edge leverage scores.
Their sum is n − 1, counting parallel edges independently.
-/
namespace GraphAlgorithms.Graph.Resistance
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m : ℕ} {G : Graph n m}

theorem value_pos (h : G.PositiveConnected) {u v : Fin n} (ne : u ≠ v) :
    0 < value h u v := by
  refine lt_of_le_of_ne (value_nonneg h u v) fun hz => ?_
  have bound := drop_sq_le h u v (Pi.single u 1)
  norm_num [← hz, Pi.single_eq_of_ne ne.symm] at bound

theorem leverage_le_one (h : G.PositiveConnected) (e : Fin m) :
    G.weight e * value h (G.src e) (G.dst e) ≤ 1 := by
  let R := value h (G.src e) (G.dst e)
  rcases (value_nonneg h (G.src e) (G.dst e)).eq_or_lt with zero | pos
  · simp [← zero]
  have bound : G.weight e * R^2 ≤ R := by
    let x := voltage h (G.src e) (G.dst e)
    calc
      _ = G.weight e * (x (G.src e) - x (G.dst e)) ^ 2 := rfl
      _ ≤ G.energy x := by
        rw [Graph.energy_eq]
        exact single_le_sum (f := fun j => G.weight j * (x (G.src j)-x (G.dst j))^2)
          (fun j _ => mul_nonneg (G.nonneg j) (sq_nonneg _)) (mem_univ e)
      _ = R := (value_eq_energy h _ _).symm
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [one_mul, mul_assoc, ← sq]
  exact bound

/-- Foster's identity follows by cycling the trace to the vertex space,
where LL⁺ acts as centering. -/
theorem foster (h : G.PositiveConnected) (hn : 0 < n) :
    ∑ e, G.weight e * value h (G.src e) (G.dst e) = (n:ℝ)-1 := by
  let B := pinv h hn
  have row (e : Fin m) : G.incidence e = unit (G.src e) (G.dst e) := by
    ext i
    simp [incidence, unit, Pi.single_apply]
  have base : G.lap * B = centering n := (h.inverse hn).choose_spec.2.1
  calc
    _ = trace (diagonal G.weight * (G.incidence * B * G.incidenceᵀ)) := by
      refine sum_congr rfl fun e _ => ?_
      rw [diag_apply, diagonal_mul, mul_mul_apply, transpose_transpose, row, dotProduct_comm,
        unit_drop]
      rfl
    _ = trace (G.lap * B) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, Graph.lap]
    _ = (n:ℝ)-1 := by
      rw [base, centering, trace_sub, trace_one]
      simp [trace, nsmul_eq_mul, show (n:ℝ) ≠ 0 by positivity]

/-- Against a gradient, the feature of a pair returns its voltage drop. -/
theorem feature_gradient (h : G.PositiveConnected) (u v : Fin n) (x : Vec n) :
    feature h u v ⬝ᵥ gradient G (roots G) x = x u - x v := by
  rw [feature, gradient_dot, ← drop h]

theorem projector_gradient (h : G.PositiveConnected) (v : Vec n) :
    (∑ e, G.weight e *
      (feature h (G.src e) (G.dst e) ⬝ᵥ gradient G (roots G) v)^2) = G.energy v := by
  simp only [feature_gradient, energy_eq]

/-- A test vector in edge space need not come from a potential. The exact
solve projects it to the gradient space without increasing its squared norm. -/
theorem projector_le (h : G.PositiveConnected) (x : Vec m) :
    (∑ e, G.weight e * (feature h (G.src e) (G.dst e) ⬝ᵥ x)^2) ≤ x ⬝ᵥ x := by
  by_cases hn : 0 < n
  · let b := G.incidenceᵀ *ᵥ fun e => roots G e * x e
    have pairing (v : Vec n) : v ⬝ᵥ b = gradient G (roots G) v ⬝ᵥ x := by
      unfold b
      rw [dotProduct_mulVec, vecMul_transpose]
      refine sum_congr rfl fun e _ => ?_
      rw [incidence_apply, gradient]
      ring
    have hb : ∑ i, b i = 0 := by
      simpa [dotProduct, gradient] using pairing (fun _ => 1)
    let z := pinv h hn *ᵥ b
    have sol : G.lap *ᵥ z = b := (pinv_solution h hn hb).1
    have pair (u v : Fin n) : feature h u v ⬝ᵥ x = z u - z v := by
      rw [drop h u v, sol, pairing, feature]
    have proj : G.energy z = gradient G (roots G) z ⬝ᵥ x := by
      rw [Graph.energy, sol, pairing]
    simp only [pair, ← energy_eq]
    let g := gradient G (roots G) z
    have nonneg : 0 ≤ (x-g) ⬝ᵥ (x-g) :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x g] at nonneg
    change G.energy z = g ⬝ᵥ x at proj
    have ge : g ⬝ᵥ g = G.energy z := gradient_dot G z z
    linarith only [nonneg, proj, ge]
  have empty : m = 0 := Nat.eq_zero_of_not_pos fun hm => hn (Fin.pos (G.src ⟨0,hm⟩))
  subst m
  simp [dotProduct]

end
end GraphAlgorithms.Graph.Resistance
