import Algorithms.Matrix.Core.Theory.Types
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A sparse factor is a list of elementary elimination operations and a
positive diagonal. Its quality is a quadratic-form inequality, independent
of how the factor was constructed. No dense inverse is an input. -/
namespace MatrixAlgorithms.SparseFactor
noncomputable section
open Matrix Finset
variable {n : ℕ}

structure Edit (n : ℕ) (K : Type := ℝ) where
  dst : Fin n
  src : Fin n
  weight : K
  distinct : dst ≠ src

def Edit.apply (e : Edit n) (x : Vec n) := x + Pi.single e.dst (e.weight * x e.src)
def Edit.swap {K : Type} (e : Edit n K) : Edit n K := ⟨e.src, e.dst, e.weight, Ne.symm e.distinct⟩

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
def transposed {K : Type} (ops : List (Edit n K)) := ops.reverse.map Edit.swap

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

theorem transpose_action {u v : List (Edit n)}
    (same : run u = run v) :
    run (transposed u) = run (transposed v) := by
  funext x i
  have eq := congrArg (fun f : Vec n → Vec n => dotProduct (f (Pi.single i 1)) x) same
  simpa only [adjoint,single_dotProduct,one_mul] using eq

structure Factor (n : ℕ) where
  ops : List (Edit n)
  pivot : Vec n
  pos : ∀ i, 0 < pivot i

def quad (A : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) := dotProduct x (A *ᵥ x)
def diagEnergy (d x : Vec n) := ∑ i, d i * (x i)^2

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

/-- Zero pivots are allowed when the corresponding transformed residual
vanishes for every error vector. This is the compatibility needed by
total division in a singular solve. -/
structure Compatible (ops : List (Edit n)) (d : Vec n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  nn : ∀ i, 0 ≤ d i
  zero : ∀ e i, d i = 0 → run ops (A *ᵥ e) i = 0
  bounds : ∀ u, quad A (run (transposed ops) u) ≤ diagEnergy d u ∧
    diagEnergy d u ≤ 3 * quad A (run (transposed ops) u)

theorem Good.compatible {F : Factor n} {A : Matrix (Fin n) (Fin n) ℝ} (h : Good F A) :
    Compatible F.ops F.pivot A :=
  ⟨fun i => (F.pos i).le, fun _ i hz => ((F.pos i).ne' hz).elim, h⟩

section
variable {A} {ops : List (Edit n)} {d : Vec n}

/-- Writing y = D⁻¹ B r, the correction is Bᵀ y. -/
theorem Compatible.pairing (h : Compatible ops d A) (e u : Vec n) :
    dotProduct (A *ᵥ e) (run (transposed ops) u) =
      ∑ i, d i * (divide d (run ops (A *ᵥ e)) i * u i) := by
  rw [← adjoint]
  apply sum_congr rfl
  intro i _
  unfold divide
  by_cases hz : d i = 0
  · simp [hz,h.zero e i hz]
  field_simp

theorem Compatible.nonneg (good : Compatible ops d A) (x : Vec n) : 0 ≤ quad A x := by
  obtain ⟨u,rfl⟩ := onto (transposed ops) x
  have h := (good.bounds u).2
  have nn : 0 ≤ diagEnergy d u := sum_nonneg fun i _ =>
    mul_nonneg (good.nn i) (sq_nonneg _)
  linarith

/-- Completing squares gives both the spectral interval for the preconditioned
operator and the energy contraction for a single Richardson step. -/
theorem Compatible.correction_bounds (good : Compatible ops d A) (symm : Aᵀ = A) (e : Vec n) :
    let z := run (transposed ops) (divide d (run ops (A *ᵥ e)))
    (1/3 : ℝ) * quad A e ≤ dotProduct (A *ᵥ e) z ∧
    dotProduct (A *ᵥ e) z ≤ quad A e ∧
    quad A (e-z) ≤ (2/3 : ℝ) * quad A e := by
  let r := A *ᵥ e
  let y := divide d (run ops r)
  let z := run (transposed ops) y
  obtain ⟨u,hu⟩ := onto (transposed ops) e
  have ez : dotProduct r z = diagEnergy d y := by
    simpa only [z,diagEnergy,sq,y] using good.pairing e y
  have eu : dotProduct r (run (transposed ops) u) = quad A e := by
    rw [hu, dotProduct_comm]; rfl
  have bound : 6 * quad A e ≤ diagEnergy d u + 9 * diagEnergy d y := by
    rw [← eu, good.pairing]
    unfold diagEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change 6 * (d i * (y i * u i)) ≤ _
    linarith only [mul_nonneg (good.nn i) (sq_nonneg (u i - 3 * y i))]
  have low : quad A z ≤ diagEnergy d y := (good.bounds y).1
  have high := (good.bounds u).2
  rw [hu] at high
  have cross : dotProduct e (A *ᵥ z) = dotProduct r z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, symm]
  have expand : quad A (e-z) = quad A e - 2 * dotProduct r z + quad A z := by
    unfold quad
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, cross,
      dotProduct_comm z (A *ᵥ e)]
    change _ - (dotProduct r z - _) = _
    ring
  change (1/3 : ℝ) * quad A e ≤ dotProduct r z ∧ dotProduct r z ≤ quad A e ∧
    quad A (e-z) ≤ (2/3 : ℝ) * quad A e
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ez,bound,high]
  · linarith only [ez,low,expand,good.nonneg (e-z)]
  · linarith only [ez,bound,low,high,expand]

/-- One damped Richardson step. -/
theorem Compatible.contraction (good : Compatible ops d A) (symm : Aᵀ = A) (e : Vec n) :
    quad A (e - run (transposed ops) (divide d (run ops (A *ᵥ e)))) ≤ (2/3 : ℝ) * quad A e :=
  (good.correction_bounds symm e).2.2

/-- Four iterations per binary digit of relative energy norm accuracy. -/
theorem Compatible.accuracy (good : Compatible ops d A) (symm : Aᵀ = A)
    {b : Vec n} (v : ℕ → Vec n) (init : v 0 = 0)
    (next : ∀ k, v (k+1) = v k - run (transposed ops) (divide d (run ops (A *ᵥ v k - b))))
    {x : Vec n} (sol : A *ᵥ x = b)
    (p : ℕ) :
    quad A (v (4*p) - x) ≤ ((1/2 : ℝ)^p)^2 * quad A x := by
  have decay (k : ℕ) : quad A (v k - x) ≤ (2/3 : ℝ)^k * quad A x := by
    induction k with
    | zero => simp [init,quad,mulVec_neg]
    | succ k ih =>
      rw [next, sub_right_comm, ← sol, ← mulVec_sub, pow_succ', mul_assoc]
      exact (good.contraction symm _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  apply (decay _).trans
  apply mul_le_mul_of_nonneg_right _ (good.nonneg x)
  rw [← pow_mul, mul_comm p 2, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) p

end

theorem contraction (symm : Aᵀ = A) (good : Good F A) (e : Vec n) :
    quad A (e - correct F (A *ᵥ e)) ≤ (2/3 : ℝ) * quad A e :=
  good.compatible.contraction symm e

def step (b x : Vec n) := x - correct F (A *ᵥ x - b)

def iterate (b : Vec n) : ℕ → Vec n
  | 0 => 0
  | k+1 => step F A b (iterate b k)

/-- Four iterations per binary digit of relative energy norm accuracy. -/
theorem accuracy (symm : Aᵀ = A) (good : Good F A) {b x : Vec n} (sol : A *ᵥ x = b)
    (p : ℕ) :
    quad A (iterate F A b (4*p) - x) ≤ ((1/2 : ℝ)^p)^2 * quad A x :=
  good.compatible.accuracy symm (iterate F A b) rfl (fun _ => rfl) sol p

end
end MatrixAlgorithms.SparseFactor
