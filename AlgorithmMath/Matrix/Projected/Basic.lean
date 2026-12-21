import AlgorithmMath.Matrix.Vector.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected gradient descent on a box

The comparison is against every feasible point. A bound on the quadratic form
of the Hessian suffices, including for singular Hessians. No minimizer, spectral
decomposition or implementation of the linear map enters the algorithm.
-/
namespace MatrixAlgorithms

structure Box (n : ℕ) where
  lower : Vec n
  upper : Vec n
  ordered : ∀ i, lower i ≤ upper i

namespace Box
noncomputable section
variable {n : ℕ} (C : Box n) (A : Vec n →ₗ[ℝ] Vec n) (b : Vec n)

def Feasible (x : Vec n) := ∀ i, C.lower i ≤ x i ∧ x i ≤ C.upper i

def project (x : Vec n) : Vec n := fun i => min (max (x i) (C.lower i)) (C.upper i)

theorem feasible_project (x : Vec n) : C.Feasible (C.project x) :=
  fun i => ⟨le_min (le_max_right ..) (C.ordered i),min_le_right ..⟩

def distSq (x y : Vec n) := Vector.squaredDistance ⟨n,x,y⟩
def diameterSq := distSq C.upper C.lower

theorem distSq_nonneg (x y : Vec n) : 0 ≤ distSq x y :=
  Vector.squaredDistance_nonneg _

theorem diameter_bound {x y : Vec n} (hx : C.Feasible x) (hy : C.Feasible y) :
    distSq x y ≤ C.diameterSq := by
  unfold diameterSq distSq Vector.squaredDistance
  apply Finset.sum_le_sum
  intro i _
  have h₁ := hx i
  have h₂ := hy i
  nlinarith [mul_nonneg (show 0 ≤ C.upper i - C.lower i - (x i - y i) by linarith)
    (show 0 ≤ C.upper i - C.lower i + (x i - y i) by linarith)]

/-- Objective ½ xᵀAx − bᵀx. -/
def value (x : Vec n) := dotProduct (A x) x / 2 - dotProduct b x

structure Curvature (L : ℝ) : Prop where
  positive : 0 < L
  symm : ∀ x y, dotProduct (A x) y = dotProduct (A y) x
  convex : ∀ v, 0 ≤ dotProduct (A v) v
  smooth : ∀ v, dotProduct (A v) v ≤ L * dotProduct v v

def step (η : ℝ) (x : Vec n) := C.project (x + η • (b - A x))
def iterate (η : ℝ) (x : Vec n) (k : ℕ) := (C.step A b η)^[k] x

variable {C A} {L : ℝ} {x y : Vec n}

/-- Allows zero diagonal entries. The linear term can push the optimizer to
either face of the box. -/
theorem diagonal_curvature {d : Vec n} (h : 0 < L) (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ L) :
    Curvature (Matrix.diagonal d).mulVecLin L := by
  have eq (v : Vec n) (i : Fin n) :
      (Matrix.diagonal d).mulVecLin v i = d i * v i := Matrix.mulVec_diagonal d v i
  refine ⟨h,?_,?_,?_⟩
  · intro u v
    apply Finset.sum_congr rfl
    intro i _
    rw [eq,eq]
    ring
  · intro v
    apply Finset.sum_nonneg
    intro i _
    rw [eq,mul_assoc]
    exact mul_nonneg (bounds i).1 (mul_self_nonneg _)
  · intro v
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (bounds i).2 (mul_self_nonneg _)

theorem expansion (h : Curvature A L) (x y : Vec n) :
    value A b y = value A b x + dotProduct (A x - b) (y - x) +
      dotProduct (A (y-x)) (y-x) / 2 := by
  simp only [value,map_sub,sub_dotProduct,dotProduct_sub,h.symm y x]
  ring

private theorem clip (u v a g l r : ℝ) (hl : l ≤ v) (hr : v ≤ r)
    (hp : 0 < L) (ha : a = u + (1/L) * (-g)) :
    let p := min (max a l) r
    g * (p-v) + L/2 * (p-u)^2 ≤ L/2 * ((u-v)^2 - (p-v)^2) := by
  intro p
  have separation : 0 ≤ (a-p)*(p-v) := by
    dsimp [p]
    rcases le_total a l with h | h
    · rw [max_eq_right h,min_eq_left (hl.trans hr)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hl)
    rw [max_eq_left h]
    rcases le_total a r with k | k
    · rw [min_eq_left k,sub_self,zero_mul]
    rw [min_eq_right k]
    exact mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hr)
  have eq : L*(u-a) = g := by
    rw [ha,sub_add_cancel_left,← mul_neg,← mul_assoc,mul_one_div_cancel hp.ne']
    ring
  rw [← eq]
  linarith only [mul_nonneg hp.le separation]

private theorem projected (h : Curvature A L) (hy : C.Feasible y) (x : Vec n) :
    let p := C.step A b (1/L) x
    dotProduct (A x-b) (p-y) + L/2 * distSq p x ≤ L/2 * (distSq x y - distSq p y) := by
  intro p
  unfold dotProduct distSq Vector.squaredDistance
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact clip (x i) (y i) ((x + (1/L) • (b-A x)) i) ((A x-b) i) _ _
    (hy i).1 (hy i).2 h.positive (by simp)

/-- One step trades objective gap for a decrease of the squared distance. -/
theorem descent (h : Curvature A L) (hy : C.Feasible y) (x : Vec n) :
    let p := C.step A b (1/L) x
    value A b p - value A b y ≤ L/2 * (distSq x y - distSq p y) := by
  intro p
  have smooth := h.smooth (p-x)
  rw [show dotProduct (p-x) (p-x) = distSq p x by exact (Vector.squaredDistance_eq ⟨n,p,x⟩).symm] at smooth
  have grad : dotProduct (A x-b) (p-y) =
      dotProduct (A x-b) (p-x) - dotProduct (A x-b) (y-x) := by
    simp only [dotProduct_sub]
    ring
  have bound := projected b h hy x
  change dotProduct (A x-b) (p-y) + _ ≤ _ at bound
  rw [grad] at bound
  linarith only [expansion b h x p,expansion b h x y,h.convex (y-x),smooth,bound]

theorem iterate_succ (η : ℝ) (k : ℕ) :
    C.iterate A b η x (k+1) = C.step A b η (C.iterate A b η x k) :=
  Function.iterate_succ_apply' ..

theorem feasible_iterate (hx : C.Feasible x) (η : ℝ) (k : ℕ) :
    C.Feasible (C.iterate A b η x k) := by
  cases k with
  | zero => exact hx
  | succ => rw [iterate_succ]; exact C.feasible_project _

theorem monotone_step (h : Curvature A L) (hx : C.Feasible x) :
    value A b (C.step A b (1/L) x) ≤ value A b x := by
  have d := descent b h hx x
  rw [show distSq x x = 0 by simp [distSq,Vector.squaredDistance]] at d
  linarith only [d,mul_nonneg h.positive.le (distSq_nonneg (C.step A b (1/L) x) x)]

/-- The bound is for the last iterate, so no extra average is computed. -/
theorem potential (h : Curvature A L) (hx : C.Feasible x) (hy : C.Feasible y) (k : ℕ) :
    let p := C.iterate A b (1/L) x k
    (k : ℝ) * (value A b p - value A b y) ≤ L/2 * (distSq x y - distSq p y) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate_succ, Nat.cast_succ]
    have here := feasible_iterate (A := A) b hx (1/L) k
    have dec := mul_le_mul_of_nonneg_left (monotone_step b h here) (Nat.cast_nonneg (α := ℝ) k)
    linarith only [ih,dec,descent b h hy (C.iterate A b (1/L) x k)]

theorem convergence (h : Curvature A L) (hx : C.Feasible x) (hy : C.Feasible y)
    {k : ℕ} (hk : 0 < k) :
    value A b (C.iterate A b (1/L) x k) - value A b y ≤ L/2 * C.diameterSq / k := by
  apply (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
  rw [mul_comm]
  apply (potential b h hx hy k).trans
  apply mul_le_mul_of_nonneg_left _ (half_pos h.positive).le
  exact (sub_le_self _ (distSq_nonneg _ _)).trans (C.diameter_bound hx hy)

/-- Sufficient steps for absolute objective error ε, including singleton boxes. -/
def steps (C : Box n) (L ε : ℝ) := ⌈L/2 * C.diameterSq / ε⌉₊ + 1

theorem accuracy (h : Curvature A L) (hx : C.Feasible x) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : C.steps L ε ≤ k) :
    let p := C.iterate A b (1/L) x k
    C.Feasible p ∧ ∀ y, C.Feasible y → value A b p ≤ value A b y + ε := by
  have pos : 0 < k := Nat.lt_of_succ_le ((Nat.succ_le_succ (Nat.zero_le _)).trans hk)
  refine ⟨feasible_iterate b hx _ _,fun y hy => ?_⟩
  have count : L/2 * C.diameterSq / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hk))
  have gap : L/2 * C.diameterSq / k ≤ ε := by
    apply (div_le_iff₀ (by exact_mod_cast pos : (0 : ℝ) < k)).mpr
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp count
  linarith only [convergence b h hx hy pos,gap]

end
end Box
end MatrixAlgorithms
