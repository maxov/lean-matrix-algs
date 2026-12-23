module

public import Algorithms.Solvers.Ellipsoid.Theory.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform control of every center and factor entry. All coefficients
of a step lie on a single grid independent of the oracle, so the number
of digits in a common denominator grows only linearly in the step count. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix Finset
variable {d n : ℕ} {R : ℚ} {e : State d}

/-- Common denominator for the entries of the change of coordinates
and of the shift in the current unit ball. -/
def radix (d : ℕ) := 2 * denominator d * (mesh d)^2

theorem radix_pos (hd : 0 < d) : 0 < radix d := by
  unfold radix mesh denominator
  positivity

def Bounded (R : ℚ) (d n : ℕ) (x : ℚ) :=
  (∃ z : ℤ, x = (z:ℚ) / ((radix d : ℚ)^n * R.den)) ∧ |x| ≤ |R| * (2*(d:ℚ)+1)^n

def State.Bounded (e : State d) (R : ℚ) (n : ℕ) :=
  (∀ i, Ellipsoid.Bounded R d n (e.center i)) ∧
    ∀ i j, Ellipsoid.Bounded R d n (e.factor i j)

theorem initial_bounded (d : ℕ) (R : ℚ) : (initial d R).Bounded R 0 := by
  have hz : Bounded R d 0 0 := ⟨⟨0,by simp⟩,by simp⟩
  refine ⟨fun _ => hz,fun i j => ?_⟩
  by_cases eq : i = j
  · have h : Bounded R d 0 R := ⟨⟨R.num,by simp [Rat.num_div_den]⟩,by simp⟩
    simpa [initial,eq] using h
  · simpa [initial,eq] using hz

private def Fixed (D B x : ℚ) := (∃ z : ℤ, x = (z:ℚ) / D) ∧ |x| ≤ B

private theorem Fixed.mono {D B B' x : ℚ} (h : Fixed D B x) (le : B ≤ B') :
    Fixed D B' x := ⟨h.1,h.2.trans le⟩

private theorem Fixed.sub {D B C x y : ℚ} (h : Fixed D B x) (k : Fixed D C y) :
    Fixed D (B+C) (x-y) := by
  obtain ⟨⟨u,hu⟩,b⟩ := h
  obtain ⟨⟨v,hv⟩,c⟩ := k
  exact ⟨⟨u-v,by rw [Int.cast_sub,sub_div,hu,hv]⟩,(abs_sub _ _).trans (add_le_add b c)⟩

private theorem Fixed.mul {D E B C x y : ℚ} (h : Fixed D B x) (k : Fixed E C y) :
    Fixed (D*E) (B*C) (x*y) := by
  obtain ⟨⟨u,hu⟩,b⟩ := h
  obtain ⟨⟨v,hv⟩,c⟩ := k
  refine ⟨⟨u*v,by rw [Int.cast_mul,hu,hv,div_mul_div_comm]⟩,?_⟩
  rw [abs_mul]
  exact mul_le_mul b c (abs_nonneg _) ((abs_nonneg _).trans b)

private theorem Fixed.sum {D B : ℚ} {x : Fin d → ℚ} (h : ∀ i, Fixed D B (x i)) :
    Fixed D (d*B) (∑ i, x i) := by
  choose u hu using fun i => (h i).1
  refine ⟨⟨∑ i, u i,by simp only [Int.cast_sum,div_eq_mul_inv,Finset.sum_mul,hu]⟩,?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul univ (fun i => |x i|) B fun i _ => (h i).2

theorem direction_le (r : Fin d → ℚ) (i : Fin d) : |direction r i| ≤ 1 := by
  obtain ⟨z,hz,eq⟩ := direction_grid r i
  have p : 0 < (mesh d:ℚ) := Nat.cast_pos.mpr (mesh_pos (Nat.zero_lt_of_lt i.isLt))
  rw [eq,abs_div,abs_of_pos p,div_le_iff₀ p,one_mul,←Int.cast_abs,←Int.natCast_natAbs,
    Int.cast_natCast]
  exact_mod_cast hz

private theorem rate_le (hd : 0 < d) : 0 ≤ rate d ∧ rate d ≤ 1/128 := by
  obtain ⟨p,h,_⟩ := rate_spec hd
  exact ⟨Rat.cast_nonneg.mp p.le,by apply Rat.cast_le (K := ℝ) |>.mp; simpa using h⟩

private theorem shift_fixed (r : Fin d → ℚ) (i : Fin d) :
    Fixed (radix d) 1 (rate d * direction r i) := by
  have hd := Nat.zero_lt_of_lt i.isLt
  obtain ⟨z,_,eq⟩ := direction_grid r i
  obtain ⟨p,h⟩ := rate_le hd
  refine ⟨⟨2*(mesh d : ℤ)*z,?_⟩,?_⟩
  · rw [eq]
    unfold rate radix mesh denominator
    push_cast
    field_simp
  · rw [abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_right p (direction_le _ _)).trans (by linarith)

private theorem shape_fixed (r : Fin d → ℚ) (i j : Fin d) :
    Fixed (radix d) 2 (shape (rate d) (direction r) i j) := by
  have hd := Nat.zero_lt_of_lt i.isLt
  obtain ⟨u,_,ei⟩ := direction_grid r i
  obtain ⟨v,_,ej⟩ := direction_grid r j
  obtain ⟨p,h⟩ := rate_le hd
  simp only [shape,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  constructor
  · refine ⟨(if i = j then (radix d : ℤ) + 8*(denominator d : ℤ)*d^2 else 0) - u*v,?_⟩
    rw [ei,ej]
    unfold rate radix mesh denominator
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij] <;> field_simp
    ring
  · apply (abs_sub _ _).trans
    have first : |(1 + 4*rate d ^ 2) * (1 : Matrix (Fin d) (Fin d) ℚ) i j| ≤
        1 + 4*rate d ^ 2 := by
      have a : 0 ≤ 1+4*rate d^2 := by positivity
      by_cases hij : i = j <;> simp [Matrix.one_apply,hij,abs_of_nonneg a,a]
    rw [abs_mul (rate d / 2),abs_of_nonneg (by positivity : 0 ≤ rate d/2),abs_mul (direction r i)]
    have right := mul_le_of_le_one_right (by positivity : 0 ≤ rate d/2)
      ((mul_le_of_le_one_right (abs_nonneg _) (direction_le r j)).trans (direction_le r i))
    nlinarith


/-- Arbitrary normals, including zero, respect the same grid and entry
bounds. No geometric assumptions enter the size calculation. -/
theorem State.Bounded.step (h : e.Bounded R n) (a : Fin d → ℚ) :
    (e.step a).Bounded R (n+1) := by
  let D := (radix d : ℚ)^n * R.den
  let B := |R| *(2*(d:ℚ)+1)^n
  let r := a ᵥ* e.factor
  have factor (i j) : Fixed D B (e.factor i j) := h.2 i j
  have next (x : ℚ) (ok : Fixed (D * radix d) (B*(2*d+1)) x) :
      Ellipsoid.Bounded R d (n+1) x := by
    simpa only [Fixed,Ellipsoid.Bounded,D,B,pow_succ,mul_assoc,
      mul_comm (radix d : ℚ) (R.den : ℚ)] using ok
  have bp : 0 ≤ B := by unfold B; positivity
  constructor
  · intro i
    have hp : 0 < (radix d:ℚ) := Nat.cast_pos.mpr (radix_pos (Nat.zero_lt_of_lt i.isLt))
    have unit : Fixed (radix d) 1 1 :=
      ⟨⟨radix d,by rw [Int.cast_natCast,div_self hp.ne']⟩,by simp⟩
    have old : Fixed (D * radix d) B (e.center i) := by
      have z : Fixed D B (e.center i) := h.1 i
      simpa only [mul_one] using z.mul unit
    have shift := Fixed.sum fun j => (factor i j).mul (shift_fixed r j)
    apply next
    change Fixed _ _ (e.center i - rate d * ∑ j, e.factor i j * direction r j)
    rw [mul_sum]
    simp_rw [←mul_assoc, mul_comm (rate d) (e.factor i _), mul_assoc]
    apply (old.sub shift).mono
    nlinarith
  · intro i j
    have prod := Fixed.sum fun k => (factor i k).mul (shape_fixed r k j)
    apply next
    change Fixed _ _ ((e.factor * shape (rate d) (direction r)) i j)
    rw [Matrix.mul_apply]
    apply prod.mono
    linarith

theorem run_bounded {oracle : Oracle d} {N : ℕ} {c : Fin d → ℚ}
    (h : e.Bounded R n) (ok : run oracle N e = some c) :
    ∃ k, n ≤ k ∧ k < n+N ∧ ∀ i, Bounded R d k (c i) := by
  induction N generalizing n e with
  | zero => simp [run] at ok
  | succ m ih =>
    rw [run] at ok
    split at ok
    · cases ok
      exact ⟨n,le_rfl,by omega,h.1⟩
    · obtain ⟨k,lo,hi,hk⟩ := ih (h.step _) ok
      exact ⟨k,by omega,by omega,hk⟩

theorem solve_bounded {oracle : Oracle d} {N : ℕ} {c : Fin d → ℚ}
    (ok : solve oracle R N = some c) :
    ∃ k < N, ∀ i, Bounded R d k (c i) := by
  simpa using run_bounded (initial_bounded d R) ok

end MatrixAlgorithms.Ellipsoid
