import Algorithms.Solvers.SDP.Theory.Find

/-! Affine expressions for writing systems. A scalar inequality becomes a
one-dimensional block. A matrix of affine expressions becomes one pencil. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d n : ℕ}

abbrev Form (d : ℕ) := ℚ × (Fin d → ℚ)

namespace Form

def const (c : ℚ) : Form d := (c,0)
def coord (i : Fin d) : Form d := (0,Pi.single i 1)

noncomputable def val (f : Form d) (x : Fin d → ℝ) : ℝ := f.1 + embed f.2 ⬝ᵥ x

variable (x : Fin d → ℝ)

@[simp] theorem val_const (c : ℚ) : val (const c) x = ↑c := by
  simp [val,const,embed,dotProduct]

@[simp] theorem val_coord (i : Fin d) : val (coord i) x = x i := by
  have eq : embed (Pi.single i 1) = Pi.single i 1 := by
    ext
    simp [embed,Pi.single_apply,apply_ite Rat.cast]
  simp [val,coord,eq]

@[simp] theorem val_add (f g : Form d) : val (f+g) x = val f x + val g x := by
  simp [val,embed,dotProduct,add_mul,Finset.sum_add_distrib]
  ring

@[simp] theorem val_sub (f g : Form d) : val (f-g) x = val f x - val g x := by
  simp [val,embed,dotProduct,sub_mul,Finset.sum_sub_distrib]
  ring

@[simp] theorem val_smul (a : ℚ) (f : Form d) : val (a • f) x = a * val f x := by
  simp [val,embed,dotProduct,mul_add,mul_assoc,Finset.mul_sum]

@[simp] theorem val_sum {ι : Type} (s : Finset ι) (f : ι → Form d) :
    val (∑ i ∈ s, f i) x = ∑ i ∈ s, val (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val,dotProduct,embed]
  | insert _ _ h ih => simp only [Finset.sum_insert h,val_add,ih]

def block (A : Fin n → Fin n → Form d) (sym : ∀ i j, A j i = A i j) : Constraint d :=
  ⟨n,⟨Matrix.of fun i j => (A i j).1,fun k => Matrix.of fun i j => (A i j).2 k,
    by ext i j; exact congrArg Prod.fst (sym i j),
    fun k => by ext i j; exact congrArg (fun p : Form d => p.2 k) (sym i j)⟩⟩

def ge (f : Form d) : Constraint d :=
  block (n := 1) (fun _ _ => f) (fun _ _ => rfl)

theorem block_value (A : Fin n → Fin n → Form d) (sym : ∀ i j, A j i = A i j) :
    (block A sym).pencil.value x = Matrix.of (fun i j => val (A i j) x) := by
  ext i j
  simp [block,Pencil.value,Matrix.sum_apply,val,dotProduct,embed,mul_comm]

@[simp] theorem ge_margin (f : Form d) (r : ℝ) :
    (ge f).pencil.Margin r x ↔ r ≤ val f x := by
  unfold ge Pencil.Margin
  rw [block_value]
  have eq : (Matrix.of (fun (_ _ : Fin 1) => val f x) - r • (1 : Block 1 ℝ)) =
      Matrix.diagonal (fun _ => val f x - r) := by
    ext i j
    rw [Subsingleton.elim i j]
    simp
  rw [eq,posSemidef_diagonal_iff]
  simp [block]

end Form
end MatrixAlgorithms.SDP
