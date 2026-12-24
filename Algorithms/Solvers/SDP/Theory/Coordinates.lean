import Algorithms.Solvers.SDP.Theory.Form

/-! Coordinates of the penalized problem. Store an unrestricted square
array and take its symmetric part, so symmetry adds no equality constraints. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid
variable {d n : ℕ}

abbrev dim (d n : ℕ) := d + (d + n*n) + 1
abbrev Point (d n : ℕ) (K : Type) := Fin (dim d n) → K

def xi (n : ℕ) (i : Fin d) : Fin (dim d n) := (i.castAdd _).succ
def ui (n : ℕ) (i : Fin d) : Fin (dim d n) := (Fin.natAdd d (i.castAdd _)).succ
def yi (d : ℕ) (i j : Fin n) : Fin (dim d n) :=
  (Fin.natAdd d (Fin.natAdd d (finProdFinEquiv (i,j)))).succ

variable {K : Type} (w : Point d n K)

def primal : Fin d → K := w ∘ xi n
def aux : Fin d → K := w ∘ ui n
def dual [Field K] : Block n K :=
  Matrix.of fun i j => (1/2 : K) * (w (yi d i j) + w (yi d j i))

def point (t : K) (x u : Fin d → K) (Y : Block n K) : Point d n K :=
  Fin.cons t (Fin.append x (Fin.append u fun k =>
    Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))

variable (x u : Fin d → K) (t : K) (Y : Block n K)

@[simp] theorem primal_point : primal (point t x u Y) = x := by
  ext
  simp [primal,point,xi]

@[simp] theorem aux_point : aux (point t x u Y) = u := by
  ext
  simp [aux,point,ui]

@[simp] theorem slack_point : point t x u Y 0 = t := by
  simp [point]

theorem dual_point {Y : Block n ℝ} (sym : Yᵀ = Y) (t : ℝ) (x u : Fin d → ℝ) :
    dual (point t x u Y) = Y := by
  ext i j
  have h : Y j i = Y i j := congrFun (congrFun sym i) j
  simp only [dual,point,yi,Matrix.of_apply,Fin.cons_succ,Fin.append_right,
    Equiv.symm_apply_apply,h]
  ring

theorem inBox_point {B t : ℝ} {x u : Fin d → ℝ} {Y : Block n ℝ}
    (ht : |t| ≤ B) (hx : InBox B x) (hu : InBox B u) (hy : ∀ i j, |Y i j| ≤ B) :
    InBox B (point t x u Y) := by
  unfold InBox
  rw [Fin.forall_fin_succ,Fin.forall_fin_add]
  simp only [point,Fin.cons_zero,Fin.cons_succ,Fin.append_left,Fin.append_right]
  refine ⟨ht,hx,?_⟩
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left,Fin.append_right]
  exact ⟨hu,fun _ => hy _ _⟩

@[simp] theorem primal_embed (v : Point d n ℚ) :
    primal (embed v) = embed (primal v) := rfl

@[simp] theorem dual_embed (v : Point d n ℚ) :
    dual (embed v) = (dual v).map (Rat.castHom ℝ) := by
  ext
  simp [dual,embed]

end MatrixAlgorithms.SDP.Joint
