import Algorithms.Solvers.BoxSimplex.Kernels
import Algorithms.Matrix.Workspace.Normalize
import Algorithms.Matrix.Workspace.Sparse
import Algorithms.Matrix.Sparse.Theory.Groups

/-! An internal page model for the saddle iteration. Each player gets
fifteen interleaved vector pages. The last pair receive sparse products.
The two resident matrices may use any ordering of their records. -/
noncomputable section
namespace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM MatrixAlgorithms MatrixAlgorithms.Workspace Matrix

abbrev Idx := Fin 15
def xp (i : Idx) : Page := ⟨2+2*i.val,by omega⟩
def yp (i : Idx) : Page := ⟨3+2*i.val,by omega⟩
def page (ab : Bool) : Page := if ab then 1 else 0

theorem xp_lo (i : Idx) : 2 ≤ xp i := by change 2 ≤ 2+2*i.val; omega
theorem yp_lo (i : Idx) : 2 ≤ yp i := by change 2 ≤ 3+2*i.val; omega
theorem diff (i j : Idx) : xp i ≠ yp j := by
  intro e
  have : 2+2*i.val = 3+2*j.val := congrArg Fin.val e
  omega

structure Buffers (X Y : Type) where
  x : Idx → X → ℝ
  y : Idx → Y → ℝ

variable {X Y : Type}

def Buffers.setX (d : Buffers X Y) (i : Idx) (v : X → ℝ) :=
  {d with x := fun k => if k = i then v else d.x k}

def Buffers.setY (d : Buffers X Y) (i : Idx) (v : Y → ℝ) :=
  {d with y := fun k => if k = i then v else d.y k}

variable [Fintype X] [Fintype Y] {a w m n z : ℕ} {s t : Machine}

structure DataAt (a : ℕ) (s : Machine) (d : Buffers X Y) : Prop where
  x : ∀ i, Stored a s (xp i) (COO.flatten (d.x i))
  y : ∀ i, Stored a s (yp i) (COO.flatten (d.y i))

variable {d : Buffers X Y} {i : Idx}

theorem DataAt.setX (h : DataAt a s d) {v : X → ℝ} (out : Stored a t (xp i) (COO.flatten v))
    (fr : Changed a s t (xp i)) : DataAt a t (d.setX i v) := by
  refine ⟨fun k => ?_,fun k => fr.vector (h.y k) (diff _ _).symm⟩
  by_cases e : k = i
  · subst k
    simpa only [Buffers.setX,ite_true] using out
  simpa only [Buffers.setX,ite_eq_right e] using fr.vector (h.x k) (by
    intro eq
    have : 2+2*k.val = 2+2*i.val := congrArg Fin.val eq
    exact e (Fin.ext (by omega)))

theorem DataAt.setY (h : DataAt a s d) {v : Y → ℝ} (out : Stored a t (yp i) (COO.flatten v))
    (fr : Changed a s t (yp i)) : DataAt a t (d.setY i v) := by
  refine ⟨fun k => fr.vector (h.x k) (diff _ _),fun k => ?_⟩
  by_cases e : k = i
  · subst k
    simpa only [Buffers.setY,ite_true] using out
  simpa only [Buffers.setY,ite_eq_right e] using fr.vector (h.y k) (by
    intro eq
    have : 3+2*k.val = 3+2*i.val := congrArg Fin.val eq
    exact e (Fin.ext (by omega)))

def coeff (A : X → Y → ℝ) (ab : Bool) (i : X) (j : Y) :=
  if ab then |A i j| else A i j

def forward (A : X → Y → ℝ) (ab : Bool) (y : Y → ℝ) (i : X) :=
  ∑ j, coeff A ab i j * y j

def backward (A : X → Y → ℝ) (ab : Bool) (x : X → ℝ) (j : Y) :=
  ∑ i, if ab then |A i j| * x i else x i * A i j

def Matches (A : X → Y → ℝ) (ab : Bool)
    (M : COO (Fintype.card X) (Fintype.card Y) z) :=
  ∀ i j, M.matrix (Fintype.equivFin X i) (Fintype.equivFin Y j) = coeff A ab i j

variable {A : X → Y → ℝ} {ab : Bool} {M : COO (Fintype.card X) (Fintype.card Y) z}

theorem Matches.forward (h : Matches A ab M) (y : Y → ℝ) :
    M.matrix *ᵥ COO.flatten y = COO.flatten (forward A ab y) := by
  funext i
  obtain ⟨e,rfl⟩ := (Fintype.equivFin X).surjective i
  rw [mulVec,dotProduct,← (Fintype.equivFin Y).sum_comp,COO.flatten_at]
  unfold Matches at h
  simp only [h,COO.flatten_at,Pages.forward]

theorem Matches.backward (h : Matches A ab M) (x : X → ℝ) :
    M.matrixᵀ *ᵥ COO.flatten x = COO.flatten (backward A ab x) := by
  funext j
  obtain ⟨e,rfl⟩ := (Fintype.equivFin Y).surjective j
  rw [mulVec,dotProduct,← (Fintype.equivFin X).sum_comp,COO.flatten_at]
  unfold Matches at h
  simp only [Matrix.transpose_apply,h,COO.flatten_at,Pages.backward,coeff]
  cases ab <;> simp [mul_comm]

structure Resident (A : X → Y → ℝ) (m n z w a : ℕ) (s : Machine) : Prop where
  ready : Ready w a s
  rows : get s 34 = .inl (Fintype.card X)
  cols : get s 35 = .inl (Fintype.card Y)
  precision : get s 36 = .inl m
  count : get s 37 = .inr n
  one : get s 38 = .inr 1
  matrices : ∀ ab, ∃ M : COO (Fintype.card X) (Fintype.card Y) z,
    Matches A ab M ∧ SparsePage a s (page ab) M

theorem Resident.keep (h : Resident A m n z w a s) (fr : Before a s t 2) :
    Resident A m n z w a t := by
  refine ⟨fr.ready h.ready,?_,?_,?_,?_,?_,?_⟩
  · rw [fr.regs,h.rows]
  · rw [fr.regs,h.cols]
  · rw [fr.regs,h.precision]
  · rw [fr.regs,h.count]
  · rw [fr.regs,h.one]
  intro ab
  obtain ⟨M,eq,mat⟩ := h.matrices ab
  exact ⟨M,eq,mat.keep fun ph => fr.packed ph (by cases ab <;> decide)⟩

end RAMLib.BoxSimplex.Pages
