import Algorithms.Solvers.Chebyshev.Theory.Stopping
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Using a Chebyshev solve as a preconditioner

With a zero initial guess, a fixed number of steps defines a linear action.
The certified stopping index depends only on interval endpoints and accuracy,
so the adaptive solver also defines such an action. On the range of A it is
self-adjoint and approximates the inverse in quadratic form.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev

variable {n : ℕ} (A B : Vec n →ₗ[ℝ] Vec n) (m M : ℝ)

private theorem linear_combination (x y : Vec n) (a : ℝ) (k : ℕ) :
    solve A B (x + a • y) 0 m M k =
      solve A B x 0 m M k + a • solve A B y 0 m M k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [solve_zero]
  | one =>
    simp only [solve_one, map_zero, sub_zero, zero_add, map_add, map_smul]
    module
  | more k prev curr =>
    simp only [solve_succ_succ, curr, prev, map_add, map_sub, map_smul]
    module

/-- A fixed-count inner solve started at zero. -/
def inverseAction (k : ℕ) : Vec n →ₗ[ℝ] Vec n where
  toFun b := solve A B b 0 m M k
  map_add' x y := by simpa using linear_combination A B m M x y 1 k
  map_smul' a x := by
    have zero : solve A B 0 0 m M k = 0 := by
      have eq := linear_combination A B m M 0 0 1 k
      simpa using eq
    simpa [zero] using linear_combination A B m M 0 x a k

theorem inverseAction_apply (k : ℕ) (b : Vec n) :
    inverseAction A B m M k b = solve A B b 0 m M k := rfl

private theorem commute (k : ℕ) (x : Vec n) :
    solve A B (A (B (A x))) 0 m M k = B (A (solve A B (A x) 0 m M k)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [solve_zero]
  | one => simp [solve_one]
  | more k prev curr =>
    simp only [solve_succ_succ, curr, prev, map_add, map_sub, map_smul]

namespace Spectrum
variable {A B m M} (h : Spectrum A B m M)
include h

theorem inverseAction_symm (k : ℕ) (x y : Vec n) :
    dotProduct (A x) (inverseAction A B m M k (A y)) =
      dotProduct (A y) (inverseAction A B m M k (A x)) := by
  simp only [inverseAction_apply]
  induction k using Nat.twoStepInduction generalizing x y with
  | zero => simp [solve_zero]
  | one => simp [solve_one, dotProduct_smul, h.precond x y]
  | more k prev curr =>
    have exchange : dotProduct (A x) (B (A (solve A B (A y) 0 m M (k+1)))) =
        dotProduct (A y) (B (A (solve A B (A x) 0 m M (k+1)))) := by
      rw [h.precond x, h.symm _ (B (A x)), curr, commute]
    simp only [solve_succ_succ, map_sub, dotProduct_add, dotProduct_sub, dotProduct_smul,
      curr x y, prev x y, h.precond x y, exchange]

/-- The stopping theorem implies two-sided spectral approximation for the
action returned by a zero-start solve. The bound holds on im A even if the
energy seminorm is degenerate. -/
theorem refined {ε : ℝ} (he : 0 < ε) (small : ε < 1) :
    Spectrum A (inverseAction A B m M (stopIndex h.positive h.ordered he))
      (1-ε) (1+ε) := by
  refine ⟨sub_pos.mpr small, by linarith, h.symm, h.inverseAction_symm _, h.nonneg, ?_⟩
  intro x
  let y := inverseAction A B m M (stopIndex h.positive h.ordered he) (A x)
  have err : energy A (y - x) ≤ ε ^ 2 * energy A x := by
    have e := h.stopped h.positive h.ordered he 0 (rfl : A x = A x)
    rw [zero_sub, ← neg_one_smul ℝ x, energy_smul, neg_sq, one_pow, one_mul] at e
    have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2
    unfold energy at q
    rw [Real.sq_sqrt (h.nonneg _), mul_pow, Real.sq_sqrt (h.nonneg _)] at q
    exact q
  have upper := h.nonneg (ε • x - (y - x))
  have lower := h.nonneg (ε • x + (y - x))
  change _ ≤ dotProduct (A x) y ∧ dotProduct (A x) y ≤ _
  simp only [energy, map_sub, map_add, map_smul, add_dotProduct, sub_dotProduct,
    smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    h.symm y x] at upper lower err
  constructor <;> apply le_of_mul_le_mul_left _ he <;> linarith only [upper, lower, err]

/-- From C ⪯ u A, the image of C lies in the image of A. A vector in the
kernel of A has zero C-energy, so it is orthogonal to the image of C. -/
private theorem reachable {C : Vec n →ₗ[ℝ] Vec n} {u : ℝ}
    (symm : ∀ x y, dotProduct (C x) y = dotProduct (C y) x)
    (nonneg : ∀ x, 0 ≤ energy C x)
    (upper : ∀ x, energy C x ≤ u * energy A x)
    (x : Vec n) : ∃ y, A y = C x := by
  have total : LinearMap.range A ⊔ LinearMap.ker A = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ A.finrank_range_add_finrank_ker.ge
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    apply dotProduct_self_eq_zero.mp
    rw [h.symm y, LinearMap.mem_ker.mp hy, zero_dotProduct]
  obtain ⟨_, ⟨y, rfl⟩, z, hz, ex⟩ := Submodule.mem_sup.mp (show C x ∈
    LinearMap.range A ⊔ LinearMap.ker A by rw [total]; trivial)
  have az := LinearMap.mem_ker.mp hz
  have cz : energy C z = 0 := (upper z).trans_eq (by simp [energy, az]) |>.antisymm (nonneg z)
  have orth : dotProduct (C x) z = 0 := by
    by_contra hn
    let t := (energy C x + 1) / dotProduct (C x) z
    have id : t * dotProduct (C x) z = energy C x + 1 := div_mul_cancel₀ _ hn
    have p := nonneg (x - t • z)
    simp only [energy, map_sub, map_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, symm z x] at p id cz
    rw [cz, mul_zero, sub_zero, id] at p
    linarith [show 0 ≤ dotProduct (C x) x from nonneg x]
  rw [← ex, add_dotProduct, h.symm y, az, zero_dotProduct, zero_add,
    dotProduct_self_eq_zero] at orth
  exact ⟨y, by simpa [orth] using ex⟩

/-- Transfer an inverse spectral estimate for A to any symmetric C with
l A ⪯ C ⪯ u A. The endpoints multiply. The argument uses no inverses and
works with common nullspaces. -/
theorem transfer {C : Vec n →ₗ[ℝ] Vec n} {l u : ℝ} (hl : 0 < l) (hu : l ≤ u)
    (symm : ∀ x y, dotProduct (C x) y = dotProduct (C y) x)
    (bounds : ∀ x, l * energy A x ≤ energy C x ∧ energy C x ≤ u * energy A x) :
    Spectrum C B (l*m) (u*M) := by
  have nonneg (x : Vec n) : 0 ≤ energy C x :=
    (mul_nonneg hl.le (h.nonneg x)).trans (bounds x).1
  have reach := h.reachable symm nonneg (fun x => (bounds x).2)
  refine ⟨mul_pos hl h.positive, mul_le_mul hu h.ordered h.positive.le (hl.le.trans hu),
    symm, ?_, nonneg, ?_⟩
  · intro x y
    obtain ⟨v, ev⟩ := reach x
    obtain ⟨w, ew⟩ := reach y
    rw [← ev, ← ew, h.precond]
  intro x
  obtain ⟨y, eq⟩ := reach x
  have lower : l * energy C x ≤ energy A y := by
    have a := h.nonneg (y - l • x)
    have b := mul_le_mul_of_nonneg_left (bounds x).1 hl.le
    simp only [energy, map_sub, map_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, h.symm x y, eq] at a b ⊢
    linarith only [a, b]
  have upper : energy A y ≤ u * energy C x := by
    have a := nonneg (u • x - y)
    have b := (bounds y).2
    apply le_of_mul_le_mul_left _ (hl.trans_le hu)
    simp only [energy, map_sub, map_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, symm y x, eq] at a b ⊢
    linarith only [a, b]
  obtain ⟨lo, hi⟩ := h.bounds y
  rw [eq] at lo hi
  constructor
  · rw [mul_comm l, mul_assoc]
    apply le_trans _ lo
    unfold energy at lower
    rw [eq] at lower
    exact mul_le_mul_of_nonneg_left lower h.positive.le
  · rw [mul_comm u, mul_assoc]
    apply le_trans hi
    unfold energy at upper
    rw [eq] at upper
    exact mul_le_mul_of_nonneg_left upper (h.positive.trans_le h.ordered).le

end Spectrum

/-- Exact query counts with a nested zero-start solve as the second query.
The counters count outer C, inner A and inner B separately. -/
theorem nested_queries {K V : Type*} [Field K] [Add V] [Sub V] [Zero V] [SMul K V]
    (C A B : V → V) (b x : V) (m M l u : K) (j k : ℕ) :
    solveWith (fun y s => (C y, s + (1, 0, 0)))
      (fun v s => solveWith (fun y t => (A y, t + (0, 1, 0)))
        (fun y t => (B y, t + (0, 0, 1))) v 0 m M j s)
      b x l u k (0 : ℕ × ℕ × ℕ) =
    (solve C (fun v => solve A B v 0 m M j) b x l u k, (k, k*j, k*j)) := by
  have inner :
      (fun v (s : ℕ × ℕ × ℕ) => solveWith (fun y t => (A y, t + (0, 1, 0)))
        (fun y t => (B y, t + (0, 0, 1))) v 0 m M j s) =
      (fun v s => (solve A B v 0 m M j, s + (0, j, j))) := by
    funext v s
    rw [solveWith_cost v 0 m M A B (fun _ => (0, 1, 0)) (fun _ => (0, 0, 1))]
    simp [Prod.mk_add_mk, Prod.smul_mk]
  rw [inner, solveWith_cost b x l u C (fun v => solve A B v 0 m M j)
    (fun _ => (1, 0, 0)) (fun _ => (0, j, j))]
  simp [Prod.mk_add_mk, Prod.smul_mk]

end MatrixAlgorithms.Chebyshev
