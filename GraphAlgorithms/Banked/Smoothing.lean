import GraphAlgorithms.Banked.SmoothingRAM
import GraphAlgorithms.Banked.ElectricalCut
import GraphAlgorithms.Banked.SimpleGraph
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-! Gradient descent for graph smoothing. The exact optimizer is the
resolvent applied to the input. A weighted Cauchy–Schwarz estimate on
the error matrix yields a Euclidean contraction without eigendecomposition. -/
namespace RealRAM.Smoothing
open Matrix Finset Filter
noncomputable section
variable {n m : ℕ} (G : Graph n m)

def objective (x y : Vec n) := dotProduct (y-x) (y-x) + G.energy y

/-- Exact first-order expansion with a nonnegative quadratic remainder.
The program subtracts the linear coefficient vector divided by 2B. -/
theorem expansion (x y d : Vec n) :
    objective G x (y + d) =
      objective G x y + 2 * dotProduct (y + G.lap *ᵥ y - x) d +
        (dotProduct d d + G.energy d) := by
  have symm : dotProduct y (G.lap *ᵥ d) = dotProduct (G.lap *ᵥ y) d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, GraphAlgorithms.Graph.lap_symm]
  simp only [objective, Graph.energy, show y + d - x = y - x + d by abel, mulVec_add,
    add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
  rw [symm, dotProduct_comm d y, dotProduct_comm d x, dotProduct_comm d (G.lap *ᵥ y)]
  ring

theorem gap (x y : Vec n) :
    let f := Electrical.P G *ᵥ x
    objective G x y = objective G x f + (dotProduct (y-f) (y-f) + G.energy (y-f)) := by
  let f := Electrical.P G *ᵥ x
  have opt : f + G.lap *ᵥ f = x := by
    simpa only [add_mulVec, one_mulVec] using Electrical.solve G x
  have h := expansion G x f (y-f)
  rw [add_sub_cancel, opt, sub_self, zero_dotProduct, mul_zero, add_zero] at h
  exact h

/-- The unique global optimum is exactly the solution of the shifted
Laplacian system, including on disconnected graphs. -/
theorem minimizer_iff (x y : Vec n) :
    (∀ z, objective G x y ≤ objective G x z) ↔ (1 + G.lap) *ᵥ y = x := by
  constructor
  · intro h
    let f := Electrical.P G *ᵥ x
    have hle := h f
    rw [gap G x y] at hle
    have hz : dotProduct (y-f) (y-f) = 0 := by
      have nn : 0 ≤ dotProduct (y-f) (y-f) := sum_nonneg fun _ _ => mul_self_nonneg _
      dsimp [f] at *
      linarith [G.energy_nonneg (y - Electrical.P G *ᵥ x)]
    rw [sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)]
    exact Electrical.solve G x
  · intro h z
    rw [Electrical.unique G h, gap G x z]
    exact le_add_of_nonneg_right <| add_nonneg
      (sum_nonneg fun _ _ => mul_self_nonneg _) (G.energy_nonneg _)

theorem unique_minimizer (x : Vec n) :
    ∃! y, ∀ z, objective G x y ≤ objective G x z :=
  ⟨Electrical.P G *ᵥ x, (minimizer_iff G x _).mpr (Electrical.solve G x),
    fun y hy => Electrical.unique G ((minimizer_iff G x y).mp hy)⟩

/-- At the optimum the cost is the escape quadratic form of the draft. -/
theorem minimum_value (x : Vec n) :
    objective G x (Electrical.P G *ᵥ x) =
      dotProduct x ((1 - Electrical.P G) *ᵥ x) := by
  let f := Electrical.P G *ᵥ x
  have opt : f + G.lap *ᵥ f = x := by
    simpa only [add_mulVec, one_mulVec] using Electrical.solve G x
  have lap : G.lap *ᵥ f = x - f := by rw [← opt, add_sub_cancel_left]
  rw [sub_mulVec, one_mulVec]
  change dotProduct (f-x) (f-x) + dotProduct f (G.lap *ᵥ f) = dotProduct x (x-f)
  rw [lap]
  simp only [sub_dotProduct, dotProduct_sub]
  ring

/-- For a cut indicator, the minimum objective equals the total mass
that starts inside the cut and stops outside. -/
theorem cut_minimum (S : Finset (Fin n)) :
    IsLeast (Set.range (objective G (Cut.indicator S)))
      (∑ i ∈ S, ∑ j ∈ Sᶜ, Electrical.P G i j) := by
  rw [← Electrical.escape, Electrical.outflow_energy, ← minimum_value]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (minimizer_iff G _ _).mpr (Electrical.solve G _) z

theorem degree_le (i : Fin n) : G.degree i ≤ maxDegree G :=
  le_csSup (Set.finite_range G.degree).bddAbove (Set.mem_range_self _)

theorem maxDegree_nonneg : 0 ≤ maxDegree G := by
  cases n with
  | zero => simp [maxDegree]
  | succ n => exact (G.degree_nonneg 0).trans (degree_le G 0)

theorem one_le_bound : 1 ≤ bound G :=
  le_add_of_nonneg_right (add_nonneg (maxDegree_nonneg G) (maxDegree_nonneg G))

/-- The linear part of a gradient step. Its row and column sums are 1−1/B. -/
def kernel (B : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - B⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) - B⁻¹ • G.lap

theorem kernel_sum (B : ℝ) (i : Fin n) :
    ∑ j, kernel G B i j = 1 - B⁻¹ := by
  have h : ∑ j, G.lap i j = 0 := by
    rw [G.lap_eq]
    simp [Matrix.sub_apply, diagonal_apply, sum_sub_distrib, ← G.degree_eq]
  simp only [kernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_sub_distrib,
    ← mul_sum, h]
  simp [Matrix.one_apply]

theorem kernel_col (B : ℝ) (j : Fin n) :
    ∑ i, kernel G B i j = 1 - B⁻¹ := by
  have symm : (kernel G B)ᵀ = kernel G B := by
    rw [kernel, transpose_sub, transpose_smul, transpose_smul, transpose_one, GraphAlgorithms.Graph.lap_symm]
  simp_rw [← show ∀ i, kernel G B j i = kernel G B i j from
    fun i => congrArg (fun M => M i j) symm]
  exact kernel_sum G B j

theorem kernel_nonneg {B : ℝ} (hb : bound G ≤ B) (i j : Fin n) :
    0 ≤ kernel G B i j := by
  have hb1 := (one_le_bound G).trans hb
  have pos : 0 < B := by linarith
  have adj := G.adjacency_nonneg i j
  simp only [kernel, G.lap_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, diagonal_apply]
  split
  · have h : (1 + G.degree i) ≤ B := by
      unfold bound at hb
      linarith [degree_le G i, maxDegree_nonneg G]
    have h' : B⁻¹ * (1 + G.degree i) ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_iff₀ pos, one_mul]
      exact h
    linarith [mul_nonneg (inv_nonneg.mpr pos.le) adj]
  · simp
    exact mul_nonneg (inv_nonneg.mpr pos.le) adj

/-- Euclidean length. The default norm on functions is the sup norm,
and the square root here is only part of the specification. -/
def length₂ (y : Vec n) := Real.sqrt (∑ i, y i ^ 2)

theorem rate {B : ℝ} (hb : bound G ≤ B) : 0 ≤ 1 - B⁻¹ ∧ 1 - B⁻¹ < 1 := by
  have hB := (one_le_bound G).trans hb
  have pos : 0 < B := by linarith
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hB), sub_lt_self _ (inv_pos.mpr pos)⟩

/-- Cauchy–Schwarz in each row, followed by summation over columns.
The bound includes the zero kernel (all edges have zero weight, B = 1). -/
theorem kernel_bound {B : ℝ} (hb : bound G ≤ B) (v : Vec n) :
    length₂ (kernel G B *ᵥ v) ≤ (1 - B⁻¹) * length₂ v := by
  have row (i : Fin n) :
      ((kernel G B *ᵥ v) i)^2 ≤ (1-B⁻¹) * ∑ j, kernel G B i j * (v j)^2 := by
    have hk : ∀ j, 0 ≤ kernel G B i j := kernel_nonneg G hb i
    have c := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun j => kernel G B i j * v j)
      (f := fun j => kernel G B i j)
      (g := fun j => kernel G B i j * (v j)^2)
      (fun j _ => hk j) (fun j _ => mul_nonneg (hk j) (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))
    rw [kernel_sum] at c
    exact c
  have h : (∑ i, ((kernel G B *ᵥ v) i)^2) ≤ (1-B⁻¹)^2 * ∑ j, (v j)^2 := by
    apply (sum_le_sum fun i _ => row i).trans
    rw [← mul_sum, sum_comm]
    simp_rw [← sum_mul, kernel_col, ← mul_sum, pow_two, mul_assoc]
    exact le_rfl
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (rate G hb).1] at hr
  exact hr

theorem step_error (x y : Vec n) (B : ℝ) :
    step G x B y - Electrical.P G *ᵥ x =
      kernel G B *ᵥ (y - Electrical.P G *ᵥ x) := by
  let f := Electrical.P G *ᵥ x
  have lap : G.lap *ᵥ f = x - f := by
    have opt : f + G.lap *ᵥ f = x := by
      simpa only [add_mulVec, one_mulVec] using Electrical.solve G x
    exact eq_sub_of_add_eq' opt
  change step G x B y - f = kernel G B *ᵥ (y - f)
  rw [step, kernel, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_sub, lap]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem contraction {B : ℝ} (hb : bound G ≤ B) (x y : Vec n) :
    length₂ (step G x B y - Electrical.P G *ᵥ x) ≤
      (1 - B⁻¹) * length₂ (y - Electrical.P G *ᵥ x) := by
  rw [step_error]
  exact kernel_bound G hb _

theorem geometric {B : ℝ} (hb : bound G ≤ B) (x : Vec n) (k : ℕ) :
    length₂ (iterate G x B k - Electrical.P G *ᵥ x) ≤
      (1 - B⁻¹)^k * length₂ (Electrical.P G *ᵥ x) := by
  induction k with
  | zero => simp [iterate, length₂]
  | succ k ih =>
    rw [iterate, pow_succ', mul_assoc]
    exact (contraction G hb x _).trans (mul_le_mul_of_nonneg_left ih (rate G hb).1)

theorem converges {B : ℝ} (hb : bound G ≤ B) (x : Vec n) :
    Tendsto (fun k => length₂ (iterate G x B k - Electrical.P G *ᵥ x)) atTop (nhds 0) := by
  have ⟨h₁,h₂⟩ := rate G hb
  have upper := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).mul_const
    (length₂ (Electrical.P G *ᵥ x))
  rw [zero_mul] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => Real.sqrt_nonneg _) (geometric G hb x)

/-- End-to-end guarantee, including maximum-degree computation,
initialization and all k updates. The true minimizer is absent from RAM. -/
theorem program_error (x : Vec n) (k : ℕ) :
    Hoare program (fun s => G.Stored s ∧ Holds 1 x s ∧ s.nat 0 2 = k)
      (fun t => ∃ y, Holds 2 y t ∧ ∀ f, (∀ z, objective G x f ≤ objective G x z) →
        length₂ (y - f) ≤ (1 - (bound G)⁻¹)^k * length₂ f)
      ((38 + 20*n + 22*m) + k * (14 + 23*n + 40*m)) := by
  rw [← time_eq]
  apply (program_spec G x k).post
  intro t h
  refine ⟨_, h.2.2.1, fun f hf => ?_⟩
  rw [Electrical.unique G ((minimizer_iff G x f).mp hf)]
  exact geometric G le_rfl x k

end
end RealRAM.Smoothing
