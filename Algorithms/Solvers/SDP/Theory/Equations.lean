import Algorithms.Matrix.Rational.Theory.RealEquations
import Algorithms.Solvers.SDP.Theory.Form

/-!
# Exact affine elimination for semidefinite systems

The same substitution acts on scalar objectives, individual blocks and
whole systems. It preserves every matrix value and hence every uniform
margin. Free coordinates are original coordinates, so a bounded witness
can be passed to the lower-dimensional feasibility algorithm at the
original radius. To impose a hard box, insert the original inequalities
before substitution.
-/
namespace MatrixAlgorithms.SDP.Equations
open Matrix Ellipsoid MatrixAlgorithms.Rational.Equations

variable {m d n : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

/-- Keep the constant term, even for an originally linear objective. -/
def form (f : Form d) : Form (k A) := (f.1 + f.2 ⬝ᵥ offset A b, f.2 ᵥ* N A)

theorem form_val (f : Form d) (y : Fin (k A) → ℝ) :
    Form.val (form A b f) y = Form.val f (liftReal A b y) := by
  have h : embed (f.2 ᵥ* N A) = embed f.2 ᵥ* (N A).map (Rat.castHom ℝ) := by
    ext
    simp [embed,vecMul,dotProduct]
  rw [Form.val,form,Form.val,liftReal,dotProduct_add,dotProduct_mulVec]
  simp only [Rat.cast_add,embed_dot,h,add_assoc]
  rfl

def entry (P : Pencil d n) (i j : Fin n) : Form d :=
  (P.base i j,fun l => P.coeff l i j)

private theorem symm (P : Pencil d n) (i j : Fin n) :
    form A b (entry P j i) = form A b (entry P i j) := by
  apply congrArg
  exact Prod.ext (congrFun (congrFun P.base_symm i) j)
    (funext fun l => congrFun (congrFun (P.coeff_symm l) i) j)

def pencil (P : Pencil d n) : Pencil (k A) n :=
  (Form.block (fun i j => form A b (entry P i j)) (symm A b P)).pencil

theorem pencil_value (P : Pencil d n) (y : Fin (k A) → ℝ) :
    (pencil A b P).value y = P.value (liftReal A b y) := by
  rw [pencil,Form.block_value]
  ext i j
  rw [of_apply,form_val]
  simp [Form.val,entry,Pencil.value,Matrix.sum_apply,dotProduct,embed,mul_comm]

def constraint (B : Constraint d) : Constraint (k A) := ⟨B.order,pencil A b B.pencil⟩

def system (L : System d) : System (k A) := L.map (constraint A b)

theorem system_margin (L : System d) (r : ℝ) (y : Fin (k A) → ℝ) :
    System.Margin (system A b L) r y ↔ System.Margin L r (liftReal A b y) := by
  simp [System.Margin,system,constraint,Pencil.Margin,pencil_value]

theorem system_feasible (L : System d) (y : Fin (k A) → ℝ) :
    System.Feasible (system A b L) y ↔ System.Feasible L (liftReal A b y) := by
  simp [System.Feasible,system,constraint,Pencil.Feasible,pencil_value]


/-- Hard bounds on all original coordinates survive substitution,
including the coordinates eliminated by pivoting. -/
def boxed (L : System d) (R : ℚ) : System d :=
  L ++ List.ofFn (fun i : Fin d => Form.ge (Form.const R + Form.coord i)) ++
    List.ofFn (fun i : Fin d => Form.ge (Form.const R - Form.coord i))

theorem boxed_margin (L : System d) (R : ℚ) (r : ℝ) (x : Fin d → ℝ) :
    System.Margin (boxed L R) r x ↔ System.Margin L r x ∧ InBox ((R : ℝ) - r) x := by
  simp only [boxed,System.Margin,List.forall_mem_append]
  simp [InBox,abs_le]
  constructor
  · rintro ⟨⟨h,h₁⟩,h₂⟩
    exact ⟨h,fun i => by constructor <;> linarith [h₁ i,h₂ i]⟩
  · rintro ⟨h,hx⟩
    exact ⟨⟨h,fun i => by linarith [(hx i).1]⟩,fun i => by linarith [(hx i).2]⟩

theorem boxed_feasible (L : System d) (R : ℚ) (x : Fin d → ℝ) :
    System.Feasible (boxed L R) x ↔ System.Feasible L x ∧ InBox R x := by
  simpa [System.Margin,System.Feasible,Pencil.margin_zero] using boxed_margin L R 0 x

/-- Equality of the sets of attained objective values. No interior,
rank, size or consistency promise is needed. -/
theorem attained_iff (L : System d) (R : ℚ) (f : Form d) (v : ℝ) :
    (∃ x, A.map (Rat.castHom ℝ) *ᵥ x = embed b ∧ System.Feasible L x ∧
      InBox R x ∧ Form.val f x = v) ↔
      consistent A b = true ∧ ∃ y, System.Feasible (system A b (boxed L R)) y ∧
        Form.val (form A b f) y = v := by
  constructor
  · rintro ⟨x,hA,hL,hx,hf⟩
    refine ⟨(consistent_iff_real A b).mpr ⟨x,hA⟩,project A x,?_⟩
    rw [system_feasible,boxed_feasible,form_val,liftReal_project A b hA]
    exact ⟨⟨hL,hx⟩,hf⟩
  · rintro ⟨hc,y,hL,hf⟩
    rw [system_feasible,boxed_feasible] at hL
    rw [form_val] at hf
    exact ⟨liftReal A b y,liftReal_spec A b hc y,hL.1,hL.2,hf⟩

/-- Test consistency, run the reduced solver and reconstruct a full
rational point. A failure only rules out witnesses with the given
radius and uniform margin. -/
def find (L : System d) (B r : ℚ) : Option (Fin d → ℚ) :=
  if consistent A b then ((system A b L).find B r).map (lift A b) else none

variable {A b} {L : System d} {B r : ℚ}

theorem find_sound {x : Fin d → ℚ} (h : find A b L B r = some x) :
    A *ᵥ x = b ∧ System.Feasible L (embed x) := by
  unfold find at h
  split at h
  next hc =>
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have hL := (system_feasible A b L _).mp (System.find_sound hy)
    unfold embed at hL
    rw [liftReal_cast] at hL
    exact ⟨lift_spec A b hc y,hL⟩
  next => contradiction

theorem find_complete {z : Fin d → ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hz : InBox B z)
    (hA : A.map (Rat.castHom ℝ) *ᵥ z = embed b) (hL : System.Margin L r z) :
    ∃ x, find A b L B r = some x := by
  have hc := (consistent_iff_real A b).mpr ⟨z,hA⟩
  have hproj : System.Margin (system A b L) r (project A z) := by
    rw [system_margin,liftReal_project A b hA]
    exact hL
  obtain ⟨y,hy⟩ := System.find_complete hB hr (project_bounded A hz) hproj
  exact ⟨lift A b y,by simp [find,hc,hy]⟩

end MatrixAlgorithms.SDP.Equations
