import Algorithms.Solvers.SDP.Theory.Coordinates

/-! A rational system encoding the two semidefinite constraints,
the trace cap, absolute residuals and a single linear gap inequality. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid Form
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ)

def pEntry (i j : Fin n) : Form (dim d n) :=
  Form.const (P.base i j) + (∑ k, (P.coeff k i j) • coord (xi n k)) +
    ((1 : Block n ℚ) i j) • coord 0

theorem pSym (i j : Fin n) : pEntry P j i = pEntry P i j := by
  have h (k) : P.coeff k j i = P.coeff k i j := congrFun (congrFun (P.coeff_symm k) i) j
  have eq : P.base j i = P.base i j := congrFun (congrFun P.base_symm i) j
  simp only [pEntry,eq,h,Matrix.one_apply,eq_comm]

def yEntry (d : ℕ) (i j : Fin n) : Form (dim d n) :=
  (1/2 : ℚ) • (coord (yi d i j) + coord (yi d j i))

theorem ySym (d : ℕ) (i j : Fin n) : yEntry d j i = yEntry d i j := by
  rw [yEntry,yEntry,add_comm]

def pair (d : ℕ) (A : Block n ℚ) : Form (dim d n) :=
  ∑ i, ∑ j, A j i • yEntry d i j

def diff (i : Fin d) := Form.const (c i) - pair d (P.coeff i)

def gap (P : Pencil d n) (c : Fin d → ℚ) (R S : ℚ) : Form (dim d n) :=
  (∑ i, c i • coord (xi n i)) + S • coord 0 + pair d P.base +
    R • (∑ i, coord (ui n i))

def core : System (dim d n) :=
  [block (pEntry P) (pSym P), block (yEntry d) (ySym d),
    ge (coord 0), ge (Form.const S - ∑ i : Fin n, yEntry d i i)] ++
  List.ofFn (fun i : Fin d => ge (Form.const R - coord (xi n i))) ++
  List.ofFn (fun i : Fin d => ge (Form.const R + coord (xi n i))) ++
  List.ofFn (fun i : Fin d => ge (coord (ui n i) - diff P c i)) ++
  List.ofFn (fun i : Fin d => ge (coord (ui n i) + diff P c i))

def system : System (dim d n) :=
  ge (Form.const ε - gap P c R S) :: core P c R S

variable (w : Point d n ℝ)

theorem primal_value : (block (pEntry P) (pSym P)).pencil.value w =
    P.value (primal w) + w 0 • (1 : Block n ℝ) := by
  rw [block_value]
  ext i j
  by_cases h : i = j <;> simp [pEntry,Pencil.value,Matrix.sum_apply,Matrix.one_apply,primal,mul_comm,h]
  simp [Form.val,embed,dotProduct]

@[simp] theorem y_val (i j : Fin n) :
    val (yEntry d i j) w = dual w i j := by
  simp [dual,yEntry,mul_add]

theorem dual_value : (block (yEntry (n:=n) d) (ySym d)).pencil.value w = dual w := by
  rw [block_value]
  ext
  exact y_val w _ _

@[simp] theorem pair_val (A : Block n ℚ) :
    val (pair d A) w = (dual w * A.map (Rat.castHom ℝ)).trace := by
  simp [pair,trace,Matrix.mul_apply,mul_comm]

@[simp] theorem diff_val (i : Fin d) :
    val (diff P c i) w = P.residual (embed c) (dual w) i := by
  simp [diff,Pencil.residual,embed]

theorem gap_val : val (gap P c R S) w =
    embed c ⬝ᵥ primal w + S * w 0 + (dual w * P.base.map (Rat.castHom ℝ)).trace +
      R * ∑ i, aux w i := by
  simp [gap,dotProduct,embed,aux,primal]

end MatrixAlgorithms.SDP.Joint
