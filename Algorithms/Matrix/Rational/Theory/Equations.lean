import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-!
# Parametrizing rational linear equations by actual coordinates

Bareiss elimination supplies a basis for the kernel and a particular
solution if consistent. Its basis restricted to the nonpivot columns is
the identity. Subtracting off the nonpivot coordinates of the particular
solution therefore identifies each free variable with one original
coordinate. A bound on all original coordinates remains valid for the
parameters, even for real solutions and redundant systems.
-/
namespace MatrixAlgorithms.Rational.Equations
open Cslib Cslib.LinearAlgebra Matrix

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

def free : List ℕ := (rationalElim (RowTable.ofMatrix A)).nonPivotCols

def k : ℕ := (ratKernelBasis (RowTable.ofMatrix A)).length

theorem free_length : (free A).length = k A := (List.length_map _).symm

theorem k_eq : k A = d - A.rank := by
  have h := rationalElim_spec (RowTable.ofMatrix A)
  obtain ⟨_,_,_,_,hr,_,_,_,_,_,hk,_⟩ := h
  rw [hr,RowTable.toMatrix_ofMatrix] at hk
  exact hk

private theorem mem_free {c : ℕ} (h : c ∈ free A) :
    c < d ∧ c ∉ (bareissElim (clearDenoms (RowTable.ofMatrix A))).pivotCols := by
  simpa [free,rationalElim,computeNonPivotCols] using h

def column (i : Fin (k A)) : Fin d :=
  ⟨(free A)[i.val]'(by rw [free_length]; exact i.isLt), (mem_free A (List.getElem_mem _)).1⟩

theorem column_injective : Function.Injective (column A) := by
  intro i j e
  have h : (free A).Nodup := List.nodup_range.filter _
  exact Fin.ext (h.getElem_inj_iff.mp (congrArg Fin.val e))

def project {K : Type} (x : Fin d → K) : Fin (k A) → K := fun i => x (column A i)

/-- The columns in the supplied order form a basis of the null space. -/
def N : Matrix (Fin d) (Fin (k A)) ℚ :=
  Matrix.of fun i j => (ratKernelBasis (RowTable.ofMatrix A))[j.val].getD i.val 0

theorem range_N : LinearMap.range (N A).mulVecLin = LinearMap.ker A.mulVecLin := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := rationalElim_spec (RowTable.ofMatrix A)
  rw [RowTable.toMatrix_ofMatrix] at h
  rw [Matrix.range_mulVecLin]
  exact h


theorem N_column (i j : Fin (k A)) : N A (column A i) j = if i = j then 1 else 0 := by
  let st := bareissElim (clearDenoms (RowTable.ofMatrix A))
  have notPiv : (column A i).val ∉ st.pivotCols := (mem_free A (List.getElem_mem _)).2
  have miss : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == (column A i).val) =
      none := List.find?_eq_none.2 fun ⟨_,c⟩ h => by
    simpa using fun e : c = (column A i).val => notPiv (e ▸ (List.of_mem_zip h).2)
  have hj : j.val < (free A).length := (free_length A).symm ▸ j.isLt
  have h : (column A i).val < st.table.numCols := by
    exact (bareissElim_inv (clearDenoms_wellFormed (RowTable.ofMatrix A))).dims.2.symm ▸
      (column A i).isLt
  rw [N,of_apply,
    show (ratKernelBasis (RowTable.ofMatrix A))[j.val] =
      buildKernelVec st ((free A)[j.val]'hj) from List.getElem_map _,
    buildKernelVec,List.getD_map_range _ 0 h,miss]
  change (if (column A i).val = (column A j).val then (1 : ℚ) else 0) = _
  simp only [Fin.val_inj,(column_injective A).eq_iff]

theorem project_mulVec (y : Fin (k A) → ℚ) : project A (N A *ᵥ y) = y := by
  ext i
  simp [project,mulVec,dotProduct,N_column]

theorem homogeneous (y : Fin (k A) → ℚ) : A *ᵥ (N A *ᵥ y) = 0 := by
  change (N A).mulVecLin y ∈ LinearMap.ker A.mulVecLin
  rw [← range_N]
  exact LinearMap.mem_range_self _ _

theorem mulVec_project {x : Fin d → ℚ} (h : A *ᵥ x = 0) :
    N A *ᵥ project A x = x := by
  have hx : x ∈ LinearMap.range (N A).mulVecLin := by rw [range_N]; exact h
  obtain ⟨y,hy⟩ := hx
  change N A *ᵥ y = x at hy
  rw [← hy,project_mulVec]


def solution := (ratSolve ⟨RowTable.ofMatrix A,List.ofFn b⟩).solution

def consistent : Bool := (solution A b).isSome

theorem consistent_iff : consistent A b = true ↔ ∃ x, A *ᵥ x = b := by
  have hs := (ratSolve_spec ⟨RowTable.ofMatrix A,List.ofFn b⟩).2
  simp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,RowTable.toMatrix_ofMatrix,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,Fin.isLt,dite_eq_left,Fin.eta,
    Option.getD_some] at hs
  rw [consistent,Option.isSome_iff_ne_none,solution,Ne,hs,not_not]

def candidate : Fin d → ℚ := fun i => ((solution A b).getD []).getD i.val 0

theorem candidate_spec (hc : consistent A b = true) : A *ᵥ candidate A b = b := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hc
  have hs := ((ratSolve_spec ⟨RowTable.ofMatrix A,List.ofFn b⟩).1 x hx).2
  unfold candidate
  rw [hx]
  simpa [List.getD_eq_getElem?_getD] using hs

/-- A normalized solution, with zero entries on the chosen free coordinates. -/
def offset : Fin d → ℚ := candidate A b - N A *ᵥ project A (candidate A b)

theorem project_offset : project A (offset A b) = 0 := by
  change project A (candidate A b) - project A (N A *ᵥ project A (candidate A b)) = 0
  rw [project_mulVec,sub_self]

theorem offset_spec (hc : consistent A b = true) : A *ᵥ offset A b = b := by
  rw [offset,mulVec_sub,homogeneous,sub_zero,candidate_spec A b hc]

def lift (y : Fin (k A) → ℚ) := offset A b + N A *ᵥ y

theorem lift_spec (hc : consistent A b = true) (y : Fin (k A) → ℚ) :
    A *ᵥ lift A b y = b := by
  rw [lift,mulVec_add,offset_spec A b hc,homogeneous,add_zero]

theorem project_lift (y : Fin (k A) → ℚ) : project A (lift A b y) = y := by
  change project A (offset A b) + project A (N A *ᵥ y) = y
  rw [project_offset,project_mulVec,zero_add]

theorem lift_project {x : Fin d → ℚ} (h : A *ᵥ x = b) : lift A b (project A x) = x := by
  have hc := (consistent_iff A b).mpr ⟨x,h⟩
  have hx := mulVec_project A (x := x - offset A b) (by
    rw [mulVec_sub,h,offset_spec A b hc,sub_self])
  have hp : project A (x - offset A b) = project A x := by
    change project A x - project A (offset A b) = project A x
    rw [project_offset,sub_zero]
  rw [hp] at hx
  rw [lift,hx,add_sub_cancel]

end MatrixAlgorithms.Rational.Equations
