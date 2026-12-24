module

public import Algorithms.Solvers.Ellipsoid.Theory.Normal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weak oracle contracts modeled on Grötschel, Lovász and Schrijver.
All neighborhoods use closed Euclidean balls. Near membership includes
an actual witness, even for sets which are not closed. Weak comparisons
are made on the eroded set, and cutting normals have infinity norm one. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ}

def Inner (K : (Fin d → ℝ) → Prop) (δ : ℝ) (x : Fin d → ℝ) :=
  ∀ z, (z-x) ⬝ᵥ (z-x) ≤ δ^2 → K z

def Near (K : (Fin d → ℝ) → Prop) (δ : ℝ) (x : Fin d → ℝ) :=
  ∃ z, K z ∧ (x-z) ⬝ᵥ (x-z) ≤ δ^2

def OuterBound (K : (Fin d → ℝ) → Prop) (R : ℝ) :=
  ∀ x, K x → x ⬝ᵥ x ≤ R^2

def WeakSeparation (oracle : Oracle d) (K : (Fin d → ℝ) → Prop) (δ : ℝ) :=
  ∀ y, match oracle y with
    | none => Near K δ (embed y)
    | some a => UnitNormal a ∧
        ∀ x, Inner K δ x → embed a ⬝ᵥ (x - embed y) ≤ δ

def WeakMaximum (K : (Fin d → ℝ) → Prop) (ε : ℝ) (p : Fin d → ℚ)
    (answer : Option (Fin d → ℚ)) :=
  match answer with
  | none => ∀ x, ¬ Inner K ε x
  | some z => Near K ε (embed z) ∧
      ∀ x, Inner K ε x → embed p ⬝ᵥ x ≤ embed p ⬝ᵥ embed z + ε

def WeakOptimization (opt : Oracle d) (K : (Fin d → ℝ) → Prop) (δ : ℝ) :=
  ∀ p, WeakMaximum K δ p (opt p)

variable {K : (Fin d → ℝ) → Prop} {x y : Fin d → ℝ} {r s : ℝ}

theorem Inner.mem (h : Inner K r x) : K x :=
  h x (by rw [sub_self,zero_dotProduct]; exact sq_nonneg r)

theorem Inner.shrink (h : Inner K s x) (p : 0 ≤ r) (le : r ≤ s) : Inner K r x :=
  fun z hz => h z (hz.trans ((sq_le_sq₀ p (p.trans le)).mpr le))

theorem Near.enlarge (h : Near K r x) (p : 0 ≤ r) (le : r ≤ s) : Near K s x := by
  obtain ⟨z,hz,dist⟩ := h
  exact ⟨z,hz,dist.trans ((sq_le_sq₀ p (p.trans le)).mpr le)⟩

theorem dot_bound (rp : 0 ≤ r) (sp : 0 ≤ s) (hx : x ⬝ᵥ x ≤ r^2)
    (hy : y ⬝ᵥ y ≤ s^2) : |x ⬝ᵥ y| ≤ r*s := by
  have h : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
    simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [←sq_le_sq₀ (abs_nonneg _) (mul_nonneg rp sp),sq_abs,mul_pow]
  exact h.trans (mul_le_mul hx hy nn (sq_nonneg _))

theorem add_bound (rp : 0 ≤ r) (sp : 0 ≤ s) (hx : x ⬝ᵥ x ≤ r^2)
    (hy : y ⬝ᵥ y ≤ s^2) : (x+y) ⬝ᵥ (x+y) ≤ (r+s)^2 := by
  have le := (abs_le.mp (dot_bound rp sp hx hy)).2
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  linarith

theorem Inner.shift {t : ℝ} (h : Inner K t x) (rp : 0 ≤ r) (sp : 0 ≤ s)
    (le : r+s ≤ t) (hy : (y-x) ⬝ᵥ (y-x) ≤ s^2) : Inner K r y := by
  intro z hz
  have bound := add_bound rp sp hz hy
  rw [sub_add_sub_cancel] at bound
  exact h z (bound.trans ((sq_le_sq₀ (by positivity) ((add_nonneg rp sp).trans le)).mpr le))

end MatrixAlgorithms.Ellipsoid
