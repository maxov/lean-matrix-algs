import Algorithms.Laplacian.Solve.Theory.Pseudoinverse
import Foundations.Probability.Cube

/-!
# Effective resistance and the weighted incidence embedding

Inject one unit of current at u and remove it at v. The potential drop equals
the squared norm of the weighted incidence vector of the solution, even when
u = v. These are reference values only. A sketch will use one solve per row
of random signs, independently of the queried pairs.
-/
namespace GraphAlgorithms.Graph.Resistance
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m : ℕ} {G : Graph n m}

/-- The zero-sum demand for one pair. -/
def unit (u v : Fin n) : Vec n := Pi.single u 1 - Pi.single v 1

theorem unit_sum (u v : Fin n) : ∑ i, unit u v i = 0 := by
  simp [unit, sum_sub_distrib, Pi.single_apply]

theorem unit_drop (u v : Fin n) (x : Vec n) : x ⬝ᵥ unit u v = x u - x v := by
  rw [unit, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]

/-- The centered voltage produced by the pair demand. -/
def voltage (h : G.PositiveConnected) (u v : Fin n) :=
  pinv h (Fin.pos u) *ᵥ unit u v

theorem voltage_solves (h : G.PositiveConnected) (u v : Fin n) :
    G.lap *ᵥ voltage h u v = unit u v :=
  (pinv_solution h _ (unit_sum u v)).1

/-- Effective resistance measured as the voltage drop per unit current. -/
def value (h : G.PositiveConnected) (u v : Fin n) : ℝ :=
  voltage h u v u - voltage h u v v

theorem drop (h : G.PositiveConnected) (u v : Fin n) (x : Vec n) :
    x u - x v = voltage h u v ⬝ᵥ (G.lap *ᵥ x) := by
  rw [← unit_drop, ← voltage_solves h u v, dotProduct_mulVec, ← mulVec_transpose,
    G.lap_symm, dotProduct_comm]

theorem value_eq_energy (h : G.PositiveConnected) (u v : Fin n) :
    value h u v = G.energy (voltage h u v) :=
  drop h u v _

theorem value_nonneg (h : G.PositiveConnected) (u v : Fin n) : 0 ≤ value h u v := by
  rw [value_eq_energy]
  exact G.energy_nonneg _

@[simp] theorem value_self (h : G.PositiveConnected) (u : Fin n) : value h u u = 0 :=
  sub_self _

/-- Apply an edge scale to each voltage drop. -/
def gradient (G : Graph n m) (a : Vec m) (x : Vec n) : Vec m :=
  fun e => a e * (x (G.src e) - x (G.dst e))

def roots (G : Graph n m) : Vec m := fun e => Real.sqrt (G.weight e)

theorem roots_sq (G : Graph n m) (e : Fin m) : roots G e ^ 2 = G.weight e :=
  Real.sq_sqrt (G.nonneg e)

theorem gradient_dot (G : Graph n m) (x y : Vec n) :
    gradient G (roots G) x ⬝ᵥ gradient G (roots G) y = x ⬝ᵥ (G.lap *ᵥ y) := by
  rw [lap_apply, dotProduct_mulVec, vecMul_transpose]
  refine sum_congr rfl fun e _ => ?_
  rw [incidence_apply, gradient, gradient, flux, mul_mul_mul_comm, ← sq, roots_sq]
  ring

theorem gradient_energy (G : Graph n m) (x : Vec n) :
    SC.energy (gradient G (roots G) x) = G.energy x := by
  simpa only [SC.energy, sq, dotProduct, Graph.energy] using gradient_dot G x x

/-- Each voltage drop is a linear functional with squared norm given by the
corresponding effective resistance in the graph energy seminorm. -/
theorem drop_sq_le (h : G.PositiveConnected) (u v : Fin n) (x : Vec n) :
    (x u - x v)^2 ≤ value h u v * G.energy x := by
  rw [drop h, ← gradient_dot, value_eq_energy, ← gradient_energy, ← gradient_energy G x]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

def feature (h : G.PositiveConnected) (u v : Fin n) : Vec m :=
  gradient G (roots G) (voltage h u v)

theorem feature_energy (h : G.PositiveConnected) (u v : Fin n) :
    SC.energy (feature h u v) = value h u v := by
  rw [feature, gradient_energy, value_eq_energy]

end
end GraphAlgorithms.Graph.Resistance
