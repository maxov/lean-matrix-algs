import Algorithms.Solvers.Ellipsoid.Theory.Maximize
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Optimization over a family of exponentially many linear inequalities
given implicitly by a rectangular matrix A and weight α. The feasible set
is the unit ball of α‖x‖₁ + ‖A x‖₁, with α > 0. A query constructs
one maximizing sign assignment from x and A x. -/
namespace MatrixAlgorithms.SDP.Uncertainty
open Matrix Ellipsoid Finset
variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (α : ℚ)

def signs (s : Fin d → Bool) : Fin d → ℚ := fun i => if s i then 1 else -1

def normal (s : Fin d → Bool) (t : Fin m → Bool) :=
  α • signs s + (signs t ᵥ* A)

def Feasible (x : Fin d → ℝ) :=
  ∀ s t, embed (normal A α s t) ⬝ᵥ x ≤ 1

def select (v : Fin d → ℚ) : Fin d → Bool := fun i => decide (0 ≤ v i)

def direction (v : Fin d → ℚ) := normal A α (select v) (select (A *ᵥ v))

def oracle : Oracle d := fun v =>
  let a := direction A α v
  if a ⬝ᵥ v ≤ 1 then none else some a

noncomputable def loss (x : Fin d → ℝ) :=
  (α:ℝ) * (∑ i, |x i|) + ∑ j, |(A.map (Rat.castHom ℝ) *ᵥ x) j|

theorem assignments (d m : ℕ) :
    Fintype.card ((Fin d → Bool) × (Fin m → Bool)) = 2^(d+m) := by
  simp [pow_add]

theorem distinct (ha : α ≠ 0) (t : Fin m → Bool) :
    Function.Injective fun s => normal A α s t := by
  intro s u eq
  have h := smul_right_injective (Fin d → ℚ) ha (add_right_cancel eq)
  funext i
  have h' := congrFun h i
  cases h₁ : s i <;> cases h₂ : u i <;> norm_num [signs,h₁,h₂] at h' <;> rfl

theorem dot (x : Fin d → ℝ) (s t) :
    embed (normal A α s t) ⬝ᵥ x =
      (α:ℝ)*(embed (signs s) ⬝ᵥ x) +
      embed (signs t) ⬝ᵥ (A.map (Rat.castHom ℝ) *ᵥ x) := by
  have add (u v : Fin d → ℚ) : embed (u+v) = embed u + embed v := by ext; simp [embed]
  have map : embed (signs t ᵥ* A) = embed (signs t) ᵥ* A.map (Rat.castHom ℝ) :=
    funext (RingHom.map_vecMul (Rat.castHom ℝ) A (signs t))
  rw [normal,add,embed_smul,map,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_mulVec]

private theorem signed_le (x : Fin d → ℝ) (s) : embed (signs s) ⬝ᵥ x ≤ ∑ i, |x i| := by
  refine sum_le_sum fun i _ => ?_
  cases eq : s i <;> simp [signs,embed,eq,le_abs_self,neg_le_abs]

private theorem signed_eq (x : Fin d → ℝ) :
    embed (signs fun i => decide (0 ≤ x i)) ⬝ᵥ x = ∑ i, |x i| := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ x i
  · simp [signs,embed,h,abs_of_nonneg h]
  · simp [signs,embed,h,abs_of_neg (lt_of_not_ge h)]

theorem feasible_iff (ha : 0 ≤ α) (x : Fin d → ℝ) :
    Feasible A α x ↔ loss A α x ≤ 1 := by
  constructor
  · intro h
    have hit := h (fun i => decide (0 ≤ x i))
      (fun j => decide (0 ≤ (A.map (Rat.castHom ℝ) *ᵥ x) j))
    rwa [dot,signed_eq,signed_eq] at hit
  intro le s t
  rw [dot]
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (signed_le _ s) (Rat.cast_nonneg.mpr ha)) (signed_le _ t)) le

theorem direction_value (v : Fin d → ℚ) :
    ((direction A α v ⬝ᵥ v : ℚ):ℝ) = loss A α (embed v) := by
  have pick {n : ℕ} (y : Fin n → ℚ) : select y = fun i => decide (0 ≤ embed y i) := by
    funext i
    simp [select,embed]
  have map : embed (A *ᵥ v) = A.map (Rat.castHom ℝ) *ᵥ embed v :=
    funext (RingHom.map_mulVec (Rat.castHom ℝ) A v)
  rw [direction,embed_dot,dot,loss,←map,pick,pick,signed_eq,signed_eq]

theorem accepted (ha : 0 ≤ α) (v : Fin d → ℚ) :
    oracle A α v = none ↔ Feasible A α (embed v) := by
  rw [feasible_iff A α ha,←direction_value]
  simp [oracle]
  norm_cast

theorem separates : Separates (oracle A α) (Feasible A α) := by
  intro v a cut x hx
  unfold oracle at cut
  dsimp only at cut
  split at cut
  · contradiction
  next h =>
    cases cut
    refine ⟨fun z => h (by rw [z,zero_dotProduct]; exact zero_le_one),?_⟩
    rw [dotProduct_sub,sub_nonpos,←embed_dot]
    exact (hx _ _).trans (by exact_mod_cast (not_le.mp h).le)

theorem convex : Convex ℝ {x | Feasible A α x} := by
  intro x hx y hy a b ha hb hab s t
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_of_le_one_right ha (hx s t))
    (mul_le_of_le_one_right hb (hy s t))).trans_eq hab

def width := 1 + α*d + ∑ i, ∑ j, |A i j|

def solve (p : Fin d → ℚ) (ε : ℚ) :=
  maximize (oracle A α) p α⁻¹ (width A α)⁻¹ ε

variable {α}

theorem width_pos (ha : 0 < α) : 0 < width A α := by
  unfold width
  positivity

theorem outer (ha : 0 < α) : OuterBound (Feasible A α) (↑(α⁻¹) : ℝ) := by
  intro x hx
  have h := (feasible_iff A α ha.le _).mp hx
  have le : ∑ i, |x i| ≤ ((α⁻¹:ℚ):ℝ) := by
    rw [Rat.cast_inv,←one_div,le_div_iff₀' (Rat.cast_pos.mpr ha)]
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)) h
  calc
    _ ≤ ∑ i, |x i| * (∑ j, |x j|) := sum_le_sum fun i _ => by
      rw [←sq,←sq_abs,sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i))
        (abs_nonneg _)
    _ ≤ _ := by
      rw [←sum_mul,←sq]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) le _

theorem inner (ha : 0 < α) : Inner (Feasible A α) (↑((width A α)⁻¹) : ℝ) 0 := by
  intro x hx
  rw [sub_zero] at hx
  let r : ℝ := ↑((width A α)⁻¹)
  have rp : 0 < r := Rat.cast_pos.mpr (inv_pos.mpr (width_pos A ha))
  have le (i : Fin d) : |x i| ≤ r := by
    rw [←sq_le_sq₀ (abs_nonneg _) rp.le,sq_abs,sq]
    exact (single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)).trans hx
  have vec (i : Fin m) :
      |(A.map (Rat.castHom ℝ) *ᵥ x) i| ≤ (∑ j, |(A i j:ℝ)|) * r := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs (fun j => (A i j:ℝ) * x j) univ).trans ?_
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (le j) (abs_nonneg _)
  rw [feasible_iff A α ha.le,loss]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => le i)) (Rat.cast_nonneg.mpr ha.le))
    (sum_le_sum (fun i _ => vec i))) ?_
  have eq : (width A α:ℝ) * r = 1 := by
    unfold r
    rw [Rat.cast_inv,mul_inv_cancel₀ (Rat.cast_pos.mpr (width_pos A ha)).ne']
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_mul]
  unfold width at eq
  push_cast at eq
  linarith only [eq,rp]

/-- Only the matrix, weight, objective and tolerance are supplied. The
algorithm returns a feasible rational point whose objective is at most ε
below the value of any real feasible competitor. -/
theorem solve_spec (p : Fin d → ℚ) (ha : 0 < α) {ε : ℚ} (he : 0 < ε) :
    ∃ z, solve A α p ε = some z ∧ Feasible A α (embed z) ∧
      ∀ x, Feasible A α x → embed p ⬝ᵥ x ≤ embed p ⬝ᵥ embed z + ε :=
  maximize_complete (oracle A α) p (inv_pos.mpr ha) (inv_pos.mpr (width_pos A ha))
    he (convex A α) (outer A ha) (separates A α) (fun v => (accepted A α ha.le v).mp) (inner A ha)

end MatrixAlgorithms.SDP.Uncertainty
