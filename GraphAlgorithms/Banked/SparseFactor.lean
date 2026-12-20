import GraphAlgorithms.Banked.ElectricalBase
import GraphAlgorithms.Banked.SimpleGraph

/-! A sparse factor is a list of elementary elimination operations and a
positive diagonal. Its quality is a quadratic-form inequality, independent
of how the factor was constructed. No dense inverse is an input. -/
namespace RealRAM.SparseFactor
noncomputable section
open Matrix Finset
variable {n m : ℕ}

structure Edit (n : ℕ) where
  dst : Fin n
  src : Fin n
  weight : ℝ
  distinct : dst ≠ src

def Edit.apply (e : Edit n) (x : Vec n) := x + Pi.single e.dst (e.weight * x e.src)
def Edit.swap (e : Edit n) : Edit n := ⟨e.src, e.dst, e.weight, Ne.symm e.distinct⟩

theorem Edit.onto (e : Edit n) : Function.Surjective e.apply := by
  intro y
  refine ⟨y - Pi.single e.dst (e.weight * y e.src), ?_⟩
  simp [Edit.apply, Pi.single_eq_of_ne (Ne.symm e.distinct)]

theorem Edit.adjoint (e : Edit n) (x y : Vec n) :
    dotProduct (e.apply x) y = dotProduct x (e.swap.apply y) := by
  rw [Edit.apply, Edit.apply, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single]
  unfold swap
  ring

def run (ops : List (Edit n)) (x : Vec n) := ops.foldl (fun y op => op.apply y) x
def transposed (ops : List (Edit n)) := ops.reverse.map Edit.swap

theorem onto (ops : List (Edit n)) : Function.Surjective (run ops) := by
  induction ops with
  | nil => exact Function.surjective_id
  | cons e _ ih => exact ih.comp e.onto

theorem adjoint (ops : List (Edit n)) (x y : Vec n) :
    dotProduct (run ops x) y = dotProduct x (run (transposed ops) y) := by
  induction ops generalizing x with
  | nil => rfl
  | cons e ops ih =>
    change dotProduct (run ops (e.apply x)) y = _
    rw [ih, Edit.adjoint]
    simp [transposed, run]

structure Factor (n : ℕ) where
  ops : List (Edit n)
  pivot : Vec n
  pos : ∀ i, 0 < pivot i

def quad (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) := dotProduct x (A *ᵥ x)
def diagEnergy (d x : Vec n) := ∑ i, d i * (x i)^2

def system (G : Graph n m) (d : Vec n) := diagonal d + G.lap

theorem system_energy (G : Graph n m) (d x : Vec n) :
    quad (system G d) x = diagEnergy d x + G.energy x := by
  rw [quad, system, add_mulVec, dotProduct_add, Graph.energy]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem system_symm (G : Graph n m) (d : Vec n) : (system G d)ᵀ = system G d := by
  rw [system, transpose_add, diagonal_transpose, Electrical.lap_symm]

variable (F : Factor n) (A : Matrix (Fin n) (Fin n) ℝ)

/-- If the forward operations act by B, this is A ≤ B⁻¹ D B⁻ᵀ ≤ 3 A
in the coordinates x = Bᵀ u. For a half-to-three-halves approximation
one doubles the diagonal of the approximate factor. -/
def Good : Prop := ∀ u,
  quad A (run (transposed F.ops) u) ≤ diagEnergy F.pivot u ∧
  diagEnergy F.pivot u ≤ 3 * quad A (run (transposed F.ops) u)

def doubled : Factor n := ⟨F.ops, fun i => 2 * F.pivot i, fun i => mul_pos (by norm_num) (F.pos i)⟩

/-- The builder may output twice its pivot weights to absorb the damping
factor. This statement only relates the mathematical factor specifications. -/
theorem doubled_good (half : ∀ u, let e := quad A (run (transposed F.ops) u)
    e/2 ≤ diagEnergy F.pivot u ∧ diagEnergy F.pivot u ≤ 3*e/2) :
    Good (doubled F) A := by
  intro u
  have eq : diagEnergy (doubled F).pivot u = 2 * diagEnergy F.pivot u := by
    simp only [diagEnergy, doubled, Finset.mul_sum, mul_assoc]
  rw [eq]
  change quad A (run (transposed F.ops) u) ≤ _ ∧ _ ≤ 3 * quad A (run (transposed F.ops) u)
  obtain ⟨lo,hi⟩ := half u
  constructor <;> linarith only [lo,hi]

def divide (d r : Vec n) : Vec n := fun i => r i / d i

def correct (r : Vec n) := run (transposed F.ops) (divide F.pivot (run F.ops r))

/-- Writing y = D⁻¹ B r, the correction is Bᵀ y. -/
private theorem pairing (r u : Vec n) :
    dotProduct r (run (transposed F.ops) u) =
      ∑ i, F.pivot i * (divide F.pivot (run F.ops r) i * u i) := by
  rw [← adjoint]
  apply sum_congr rfl
  intro i _
  unfold divide
  field_simp [(F.pos i).ne']

/-- One damped Richardson step. Completing squares avoids diagonalization. -/
theorem contraction (symm : Aᵀ = A) (good : Good F A) (e : Vec n) :
    quad A (e - correct F (A *ᵥ e)) ≤ (2/3 : ℝ) * quad A e := by
  let r := A *ᵥ e
  let y := divide F.pivot (run F.ops r)
  let z := run (transposed F.ops) y
  obtain ⟨u,hu⟩ := onto (transposed F.ops) e
  have ez : dotProduct r z = diagEnergy F.pivot y := by
    simpa only [z,diagEnergy,sq,y] using pairing F r y
  have eu : dotProduct r (run (transposed F.ops) u) = quad A e := by
    rw [hu, dotProduct_comm]; rfl
  have bound : 6 * quad A e ≤ diagEnergy F.pivot u + 9 * diagEnergy F.pivot y := by
    rw [← eu, pairing]
    unfold diagEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change 6 * (F.pivot i * (y i * u i)) ≤ _
    linarith only [mul_nonneg (F.pos i).le (sq_nonneg (u i - 3 * y i))]
  have low : quad A z ≤ diagEnergy F.pivot y := (good y).1
  have high := (good u).2
  rw [hu] at high
  have cross : dotProduct e (A *ᵥ z) = dotProduct r z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symm]
  have expand : quad A (e-z) = quad A e - 2 * dotProduct r z + quad A z := by
    unfold quad
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, cross,
      dotProduct_comm z (A *ᵥ e)]
    change _ - (dotProduct r z - _) = _
    ring
  change quad A (e-z) ≤ _
  linarith only [ez,bound,low,high,expand]

def step (b x : Vec n) := x - correct F (A *ᵥ x - b)

def iterate (b : Vec n) : ℕ → Vec n
  | 0 => 0
  | k+1 => step F A b (iterate b k)

/-- Four iterations per binary digit of relative energy norm accuracy. -/
theorem accuracy (symm : Aᵀ = A) (good : Good F A) {b x : Vec n} (sol : A *ᵥ x = b)
    (p : ℕ) :
    quad A (iterate F A b (4*p) - x) ≤ ((1/2 : ℝ)^p)^2 * quad A x := by
  have decay (k : ℕ) : quad A (iterate F A b k - x) ≤ (2/3 : ℝ)^k * quad A x := by
    induction k with
    | zero => simp [iterate,quad,mulVec_neg]
    | succ k ih =>
      rw [iterate, step, sub_right_comm, ← sol, ← mulVec_sub, pow_succ', mul_assoc]
      rw [sol]
      exact (contraction F A symm good _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  obtain ⟨u,rfl⟩ := onto (transposed F.ops) x
  have h := (good u).2
  have nn : 0 ≤ diagEnergy F.pivot u := sum_nonneg fun i _ =>
    mul_nonneg (F.pos i).le (sq_nonneg _)
  apply (decay _).trans
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  rw [← pow_mul, mul_comm p 2, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) p

/-- A factor that needs no fill or sampling. It is good whenever each
diagonal shift dominates the incident weight at that vertex. -/
def localFactor (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) : Factor n :=
  ⟨[], fun i => d i + (G.degree i + G.degree i),
    fun i => add_pos_of_pos_of_nonneg (pos i) (add_nonneg (G.degree_nonneg i) (G.degree_nonneg i))⟩

theorem degree_energy (G : Graph n m) (x : Vec n) :
    diagEnergy G.degree x = ∑ e, G.weight e * (x (G.src e)^2 + x (G.dst e)^2) := by
  simp only [diagEnergy, Graph.degree, Pi.add_apply, Graph.gather, add_mul, sum_mul,
    ← sum_add_distrib]
  rw [sum_comm]
  simp [ite_mul, mul_add, sum_add_distrib]

theorem local_good (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (dom : ∀ i, G.degree i ≤ d i) : Good (localFactor G d pos) (system G d) := by
  intro x
  change quad (system G d) x ≤ _ ∧ _ ≤ 3 * quad (system G d) x
  have upper : G.energy x ≤ 2 * diagEnergy G.degree x := by
    rw [Graph.energy_eq, degree_energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    linarith only [mul_nonneg (G.nonneg e) (sq_nonneg (x (G.src e) + x (G.dst e)))]
  have le : diagEnergy G.degree x ≤ diagEnergy d x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (dom i) (sq_nonneg _)
  have diag : diagEnergy (localFactor G d pos).pivot x =
      diagEnergy d x + 2 * diagEnergy G.degree x := by
    simp [localFactor,diagEnergy,add_mul,sum_add_distrib,two_mul]
  rw [system_energy,diag]
  constructor <;> linarith [G.energy_nonneg x]

end
end RealRAM.SparseFactor
