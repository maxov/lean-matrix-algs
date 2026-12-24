module

public import Algorithms.Solvers.Ellipsoid.Theory.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round the normalized cut towards zero in each coordinate.
Taking the integer square root of a bounded quotient avoids square
roots in the scalar field. The grid depends only on the dimension. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Finset Matrix
variable {d : ℕ}

def denominator (d : ℕ) := 128*d

def rate (d : ℕ) : ℚ := 1 / denominator d

def mesh (d : ℕ) := d * denominator d

def tick (L : ℕ) (s x : ℚ) := Nat.sqrt ⌊(L:ℚ)^2*x^2/s⌋₊

def signedTick (L : ℕ) (s x : ℚ) : ℤ :=
  let k := (tick L s x : ℤ)
  if x < 0 then -k else k

def direction (r : Fin d → ℚ) : Fin d → ℚ :=
  let s := r ⬝ᵥ r
  if s = 0 then 0 else fun i => signedTick (mesh d) s (r i) / (mesh d : ℚ)

theorem mesh_pos (hd : 0 < d) : 0 < mesh d := by
  unfold mesh denominator
  positivity

theorem rate_spec (hd : 0 < d) :
    0 < (rate d : ℝ) ∧ (rate d : ℝ) ≤ 1/128 ∧ (d:ℝ)*rate d = 1/128 := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold rate denominator
  push_cast
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),
    by field_simp⟩

theorem coord_sq_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin d → K) (i : Fin d) : v i ^ 2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _) (mem_univ i)

theorem coord_le {v : Fin d → ℝ} (h : v ⬝ᵥ v ≤ 1) (i : Fin d) : |v i| ≤ 1 := by
  simpa using sq_le_sq.mp ((coord_sq_le v i).trans (h.trans (le_of_eq (by norm_num : (1:ℝ) = 1^2))))

theorem tick_bounds (L : ℕ) {s x : ℚ} (sp : 0 < s) :
    let k := tick L s x
    (k:ℚ)^2 ≤ (L:ℚ)^2*x^2/s ∧ (L:ℚ)^2*x^2/s < ((k:ℚ)+1)^2 := by
  let u := (L:ℚ)^2*x^2/s
  have up : 0 ≤ u := by unfold u; positivity
  have le := (Nat.cast_le.mpr (Nat.sqrt_le' ⌊u⌋₊)).trans (Nat.floor_le up)
  have lt := (Nat.floor_lt up).mp (Nat.lt_succ_sqrt' ⌊u⌋₊)
  simpa only [tick,u,Nat.cast_pow,Nat.cast_succ] using And.intro le lt

theorem tick_le (L : ℕ) {s x : ℚ} (sp : 0 < s) (small : x^2 ≤ s) : tick L s x ≤ L := by
  have h := (tick_bounds L (x := x) sp).1.trans
    ((div_le_iff₀ sp).mpr (mul_le_mul_of_nonneg_left small (sq_nonneg (L:ℚ))))
  exact_mod_cast (sq_le_sq₀ (by positivity) (by positivity)).mp h

theorem direction_grid (r : Fin d → ℚ) (i : Fin d) :
    ∃ z : ℤ, z.natAbs ≤ mesh d ∧ direction r i = (z:ℚ) / mesh d := by
  by_cases hz : r ⬝ᵥ r = 0
  · exact ⟨0,by simp,by simp [direction,hz]⟩
  have sp := lt_of_le_of_ne (le_trans (sq_nonneg _) (coord_sq_le r i)) (Ne.symm hz)
  refine ⟨signedTick (mesh d) (r ⬝ᵥ r) (r i),?_,by simp [direction,hz]⟩
  have h := tick_le (mesh d) sp (coord_sq_le r i)
  simp only [signedTick]
  split <;> simpa using h

private theorem real_tick {L : ℕ} (lp : 0 < L) {s x : ℚ} (sp : 0 < s) :
    let u := (Real.sqrt (s:ℝ))⁻¹ * (x:ℝ)
    let y := (signedTick L s x : ℝ) / (L:ℝ)
    |y| ≤ |u| ∧ |y-u| ≤ 1/(L:ℝ) := by
  have p : 0 < (s:ℝ) := Rat.cast_pos.mpr sp
  have l : 0 < (L:ℝ) := by exact_mod_cast lp
  let u := (Real.sqrt (s:ℝ))⁻¹ * (x:ℝ)
  have sqr : (L:ℝ)^2 * (x:ℝ)^2 / (s:ℝ) = ((L:ℝ) * |u|)^2 := by
    rw [mul_pow,sq_abs]
    unfold u
    rw [mul_pow,inv_pow,Real.sq_sqrt p.le]
    ring
  obtain ⟨h,k⟩ := tick_bounds L (x := x) sp
  have lo := Rat.cast_le (K := ℝ) |>.mpr h
  have hi := Rat.cast_lt (K := ℝ) |>.mpr k
  push_cast at lo hi
  rw [sqr] at lo hi
  have le := (sq_le_sq₀ (by positivity) (by positivity)).mp lo
  have lt := (sq_lt_sq₀ (by positivity) (by positivity)).mp hi
  change |(signedTick L s x : ℝ) / (L:ℝ)| ≤ |u| ∧
    |(signedTick L s x : ℝ) / (L:ℝ) - u| ≤ 1/(L:ℝ)
  by_cases e : x < 0
  · have nonpos : u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (Rat.cast_nonpos.mpr e.le)
    rw [abs_of_nonpos nonpos] at le lt ⊢
    simp only [signedTick,e,ite_true,Int.cast_neg,Int.cast_natCast,neg_div,abs_neg,
      abs_of_nonneg (show 0 ≤ (tick L s x : ℝ) / L by positivity)]
    rw [abs_sub_le_iff]
    field_simp
    constructor <;> first | linarith | constructor <;> linarith
  · have nonneg : 0 ≤ u := mul_nonneg (by positivity) (Rat.cast_nonneg.mpr (le_of_not_gt e))
    rw [abs_of_nonneg nonneg] at le lt ⊢
    simp only [signedTick,e,ite_false,Int.cast_natCast,
      abs_of_nonneg (show 0 ≤ (tick L s x : ℝ) / L by positivity)]
    rw [abs_sub_le_iff]
    field_simp
    constructor <;> first | linarith | constructor <;> linarith

private theorem dot_error (hd : 0 < d) {g u x : Fin d → ℝ}
    (bound : ∀ i, |g i - u i| ≤ 1/(mesh d : ℝ)) (hx : x ⬝ᵥ x ≤ 1) :
    |g ⬝ᵥ x - u ⬝ᵥ x| ≤ (rate d : ℝ) := by
  rw [←sub_dotProduct]
  calc
    _ ≤ ∑ i, |(g-u) i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, 1/(mesh d : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (coord_le hx i)).trans (bound i)
    _ = (rate d : ℝ) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold rate mesh denominator
      push_cast
      field_simp

/-- Rounding towards zero retains a constant length and introduces
at most one step of error against every vector of norm at most one. -/
theorem direction_spec {r : Fin d → ℚ} (hd : 0 < d) (ne : r ≠ 0) :
    let g := embed (direction r)
    63/64 ≤ g ⬝ᵥ g ∧ g ⬝ᵥ g ≤ 1 ∧
      ∀ x : Fin d → ℝ, x ⬝ᵥ x ≤ 1 → embed r ⬝ᵥ x ≤ 0 → g ⬝ᵥ x ≤ (rate d : ℝ) := by
  let s := r ⬝ᵥ r
  have sp : 0 < s := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp ne))
  have p := Rat.cast_pos (K := ℝ) |>.mpr sp
  let u := (Real.sqrt (s:ℝ))⁻¹ • embed r
  have unit : u ⬝ᵥ u = 1 := by
    unfold u
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ←embed_dot,←mul_assoc,←sq,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  intro g
  have coord (i : Fin d) : |g i| ≤ |u i| ∧ |g i - u i| ≤ 1/(mesh d : ℝ) := by
    have nz : r ⬝ᵥ r ≠ 0 := sp.ne'
    simpa [g,direction,embed,nz,u,s] using real_tick (x := r i) (mesh_pos hd) sp
  have bound := fun i => (coord i).2
  refine ⟨?_,?_,?_⟩
  · have nn : 0 ≤ (g-u) ⬝ᵥ (g-u) := sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u g] at nn
    have err := (abs_sub_le_iff.mp (dot_error hd bound unit.le)).2
    linarith [(rate_spec hd).2.1]
  · rw [←unit]
    refine sum_le_sum fun i _ => ?_
    simpa only [sq] using sq_le_sq.mpr (coord i).1
  · intro x hx hr
    have geom : u ⬝ᵥ x ≤ 0 := by
      unfold u
      rw [smul_dotProduct,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
    linarith only [geom,(abs_sub_le_iff.mp (dot_error hd bound hx)).1]

end MatrixAlgorithms.Ellipsoid
