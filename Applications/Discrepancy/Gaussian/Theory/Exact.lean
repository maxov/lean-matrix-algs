import Applications.Discrepancy.Gaussian.Theory.Determinant
import Algorithms.Matrix.Elimination.Theory.GaussJordan

/-!
# Gaussian rational implementation of determinants and inverses

All scalar calculations here use pairs of ordinary reduced rationals.
The program builds vectors for each reduced matrix. The scalar operation count
analyzed in Determinant assumes materialization and reuse of the reduced
matrix at each level. This reference implementation makes no claim about
the evaluation strategy or memory usage of a Lean compiler.
-/

namespace MatrixDiscrepancy.Gaussian.Exact
open Matrix

abbrev G := ℚ × ℚ
abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) G
variable {n : ℕ}

def mul (x y : G) : G :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def div (x y : G) : G :=
  let d := y.1 * y.1 + y.2 * y.2
  (x.1 * y.1 / d + x.2 * y.2 / d, x.2 * y.1 / d - x.1 * y.2 / d)

def signed (k : ℕ) (x : G) : G :=
  (((-1:ℚ)^k)*x.1, ((-1:ℚ)^k)*x.2)

def pivot (A : Table (n+1)) : Option (Fin (n+1)) :=
  let s := Finset.univ.filter (fun i => A i 0 ≠ (0, 0))
  if h : s.Nonempty then some (s.min' h) else none

def next (A : Table (n+1)) (i : Fin (n+1)) : Table n :=
  Matrix.of fun j k =>
    A (i.succAbove j) k.succ - mul (div (A (i.succAbove j) 0) (A i 0)) (A i k.succ)

/-- Build vectors eagerly so later lookups reuse the same reduced entries. -/
def materialize (A : Table n) : Table n :=
  MatrixAlgorithms.Elimination.readMatrix (MatrixAlgorithms.Elimination.storeMatrix A)

theorem materialize_eq (A : Table n) : materialize A = A := MatrixAlgorithms.Elimination.read_store A

def evaluate : {n : ℕ} → Table n → G
  | 0, _ => (1, 0)
  | _+1, A =>
    match pivot A with
    | none => (0, 0)
    | some i => mul (signed i.val (A i 0)) (evaluate (materialize (next A i)))

noncomputable def embed (x : G) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩

theorem embed_mul (x y : G) : embed (mul x y) = embed x * embed y := by
  apply Complex.ext <;> simp [embed,mul,Complex.mul_re,Complex.mul_im]

theorem embed_sub (x y : G) : embed (x - y) = embed x - embed y := by
  apply Complex.ext <;> simp [embed]

theorem embed_div (x y : G) : embed (div x y) = embed x / embed y := by
  apply Complex.ext <;> simp [embed,div,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem embed_signed (k : ℕ) (x : G) : embed (signed k x) = (-1:ℂ)^k * embed x := by
  have h : (-1:ℂ)^k = (((-1:ℝ)^k : ℝ) : ℂ) := by simp
  rw [h]
  apply Complex.ext <;> simp [embed,signed,Complex.mul_re,Complex.mul_im, -Complex.ofReal_pow]

theorem embed_zero (x : G) : embed x = 0 ↔ x = (0, 0) := by
  simp [Complex.ext_iff,embed,Prod.ext_iff]

theorem pivot_eq (A : Table (n+1)) : first (A.map embed) = pivot A := by
  simp only [first,pivot,Matrix.map_apply,ne_eq,embed_zero]

theorem next_eq (A : Table (n+1)) (i : Fin (n+1)) :
    (next A i).map embed = reduce (A.map embed) i := by
  refine Matrix.ext fun j k => ?_
  simp only [Matrix.map_apply, next, Matrix.of_apply, embed_sub, embed_mul, embed_div, reduce]

theorem evaluate_eq (A : Table n) : embed (evaluate A) = (detRun (A.map embed)).1 := by
  induction n with
  | zero => apply Complex.ext <;> simp [detRun,evaluate,embed]
  | succ n ih =>
    rw [evaluate, detRun, pivot_eq]
    cases h : pivot A with
    | none => exact (embed_zero _).mpr rfl
    | some i =>
      dsimp only
      rw [embed_mul, embed_signed, materialize_eq, ih, next_eq, Matrix.map_apply]

theorem evaluate_correct (A : Table n) :
    embed (evaluate A) = (A.map embed).det :=
  (evaluate_eq A).trans (detRun_correct _).1

def inverse (A : Table n) : Table n :=
  let d := evaluate A
  Matrix.of fun i j => div (evaluate (A.updateRow j (Pi.single i (1,0)))) d

theorem inverse_correct (A : Table n) :
    (inverse A).map embed = (A.map embed)⁻¹ := by
  refine Matrix.ext fun i j => ?_
  have h : (A.updateRow j (Pi.single i (1,0))).map embed =
      (A.map embed).updateRow j (Pi.single i 1) := by
    refine Matrix.ext fun u v => ?_
    by_cases hu : u = j <;> by_cases hv : v = i <;>
      simp [Matrix.updateRow_apply, hu, hv, embed, Complex.ext_iff]
  rw [Matrix.map_apply, inverse, Matrix.of_apply, embed_div, evaluate_correct,
    evaluate_correct, h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply, div_eq_mul_inv, mul_comm]

end MatrixDiscrepancy.Gaussian.Exact
