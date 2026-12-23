import Applications.Discrepancy.Projection.Theory.RowSelect

/-!
# Executable weighted projector

The row selector produces a subset with independent rows. We enumerate this
subset in order and reuse the weighted transpose in the Gram matrix and
the final multiplication. The same Gauss–Jordan invariant as the RAM
inverse handles the Gram matrix, including an empty selection.
-/
namespace MatrixDiscrepancy.RationalProjector.RowSelect
open Matrix MatrixAlgorithms.Elimination
variable {n d : ℕ}

def rationalInverse (A : Matrix (Fin n) (Fin n) ℚ) := gaussJordan A

theorem rationalInverse_eq (A : Matrix (Fin n) (Fin n) ℚ) : rationalInverse A = A⁻¹ :=
  gaussJordan_eq A

variable (J : Matrix (Fin n) (Fin d) ℚ) (w : Fin d → ℚ)

/-- Select a row basis, form the weighted Gram inverse, then compute all
projected columns using the same inverse. -/
@[noinline] def projectionData : Vector (Vector ℚ d) d :=
  let s := (select J).1
  let B := storeMatrix (packedRows J s)
  let L := storeMatrix (Matrix.of fun i j => (w i)⁻¹ * readMatrix B j i)
  let H := storeMatrix (readMatrix B * readMatrix L)
  let G := storeMatrix (rationalInverse (readMatrix H))
  let U := storeMatrix (readMatrix L * readMatrix G)
  storeMatrix (1 - readMatrix U * readMatrix B)

def projection : Matrix (Fin d) (Fin d) ℚ := readMatrix (projectionData J w)

theorem projection_eq :
    projection J w = proj (restrictRows J (select J).1) w := by
  let s := (select J).1
  let e := (s.orderIsoOfFin rfl).toEquiv
  let M := restrictRows J s
  let D := diagonal fun i => (w i)⁻¹
  have hL : D * (M.submatrix e id)ᵀ = (D * Mᵀ).submatrix id e :=
    Matrix.submatrix_mul_equiv D Mᵀ id (Equiv.refl _) e
  have hG : M.submatrix e id * (D * Mᵀ).submatrix id e = (gram M w).submatrix e e := by
    rw [show M.submatrix e id * (D * Mᵀ).submatrix id e =
      (M * (D * Mᵀ)).submatrix e e from
      Matrix.submatrix_mul_equiv M (D * Mᵀ) e (Equiv.refl _) e, ← Matrix.mul_assoc]
    rfl
  have weighted (N : Matrix (Fin s.card) (Fin d) ℚ) :
      Matrix.of (fun i j => (w i)⁻¹ * N j i) = D * Nᵀ := by
    ext i j
    rw [Matrix.of_apply, diagonal_mul, transpose_apply]
  simp only [projection, projectionData, read_store, rationalInverse_eq]
  rw [weighted (packedRows J s)]
  change 1 - D * (M.submatrix e id)ᵀ * (M.submatrix e id * (D * (M.submatrix e id)ᵀ))⁻¹ *
    M.submatrix e id = proj M w
  rw [hL, hG, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rfl

end MatrixDiscrepancy.RationalProjector.RowSelect
