import MatrixAlgorithms.Banked.Inverse

/-! An executable counterpart to the dense RAM inverse. Both use the same
column, row update and reduction invariant. Here a zero pivot detects a
singular input, so the result also agrees with Mathlib in that case. -/
namespace RealRAM.Dense
open Matrix

variable {m n : ℕ} {K : Type*}

/-- Materialize entries before repeated reads from a matrix-valued function. -/
@[noinline] def storeMatrix (A : Matrix (Fin m) (Fin n) K) : Vector (Vector K n) m :=
  Vector.ofFn fun i => Vector.ofFn (A i)

def readMatrix (v : Vector (Vector K n) m) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (v[i])[j]

theorem read_store (A : Matrix (Fin m) (Fin n) K) : readMatrix (storeMatrix A) = A := by
  ext i j
  simp [readMatrix, storeMatrix]

variable [Field K] [LinearOrder K] (A : Matrix (Fin n) (Fin n) K)

private def blocks : (k : ℕ) → k ≤ n → Option (Vector (Vector K n) n)
  | 0, _ => some (storeMatrix Aᵀ)
  | k+1, hk => do
    let rows ← blocks k (Nat.le_of_succ_le hk)
    let i : Fin n := ⟨k, hk⟩
    let X := readMatrix rows
    let v := Vector.ofFn (column A X i)
    if v[i] = 0 then none
    else some (storeMatrix (eliminate X (fun j => v[j]) i))

def gaussJordan (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  match blocks A n le_rfl with
  | none => 0
  | some rows => readMatrix rows

/-- Every pivot must succeed, including the vacuous case of size zero. -/
def nonsingular : Bool := (blocks A n le_rfl).isSome

variable [IsStrictOrderedRing K]

private theorem blocks_spec (k : ℕ) (hk : k ≤ n) :
    match blocks A k hk with
    | none => ¬ IsUnit A.det
    | some rows => Reduced A (readMatrix rows) k := by
  induction k with
  | zero => simpa [blocks, read_store] using start A
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le hk)
    rw [blocks]
    cases h : blocks A k (Nat.le_of_succ_le hk) with
    | none => simp [h] at ih ⊢; exact ih
    | some rows =>
      rw [h] at ih
      let i : Fin n := ⟨k, hk⟩
      by_cases hp : column A (readMatrix rows) i i = 0
      · simpa [h, i, hp] using (fun hu => pivot hu i ih hp : ¬ IsUnit A.det)
      · simpa [h, i, hp, read_store] using reduce_step_of_ne_zero i ih hp

theorem nonsingular_iff : nonsingular A = true ↔ IsUnit A.det := by
  have h := blocks_spec A n le_rfl
  unfold nonsingular
  cases e : blocks A n le_rfl with
  | none =>
    rw [e] at h
    exact iff_of_false (by simp) h
  | some rows =>
    rw [e] at h
    have done : Reduced A (readMatrix rows) n := h
    exact iff_of_true rfl done.isUnit

theorem gaussJordan_eq : gaussJordan A = A⁻¹ := by
  have h := blocks_spec A n le_rfl
  unfold gaussJordan
  cases e : blocks A n le_rfl <;> rw [e] at h
  · exact (Matrix.nonsing_inv_apply_not_isUnit A h).symm
  · exact (Matrix.inv_eq_left_inv (Reduced.leftInverse h)).symm

/-- Transport the computed inverse to the field in which the matrix is used. -/
theorem gaussJordan_map_mul {F : Type*} [Field F] (f : K →+* F) (inv : IsUnit A.det) :
    (gaussJordan A).map f * A.map f = 1 := by
  rw [gaussJordan_eq, ← Matrix.map_mul, Matrix.nonsing_inv_mul A inv,
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- The dense RAM solver on cast inputs returns exactly the cast of the
executable solution. The bound includes inversion and the final product. -/
theorem solve_cast (f : K →+* ℝ) (inv : IsUnit A.det) (b : Fin n → K) :
    Hoare solve (Input (A.map f) (f ∘ b))
      (fun s => s.nat 0 0 = n ∧ Holds 6 (f ∘ (gaussJordan A *ᵥ b)) s) (solveTime n) := by
  have h := gaussJordan_map_mul A f inv
  have he : f ∘ (gaussJordan A *ᵥ b) = (A.map f)⁻¹ *ᵥ (f ∘ b) := by
    rw [Matrix.inv_eq_left_inv h]
    exact funext (f.map_mulVec _ _)
  rw [he]
  exact solve_eq (Matrix.isUnit_det_of_left_inverse h) _

end RealRAM.Dense
