import Algorithms.Matrix.RowMajor.Product

/-! Assembled matrix products on an empty contraction and a nonempty
rectangular contraction. -/
namespace MatrixAlgorithms.Dense.Product
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

def emptyInner : Product := ⟨⟨2,0,0⟩,2,0⟩
def rectangle : Product := ⟨⟨1,2,fun _ => ![2,3]⟩,1,fun i _ => ![4,5] i⟩

example : ∃ t, ExecutesSlice (M := real) 8 (program.program 16)
    (.initList (.inl 0) (productEnc.encode emptyInner))
    [.inl 2,.inl 2,.inl 4,.inr 0,.inr 0,.inr 0,.inr 0] t ∧ t ≤ 49 := by
  have ok : ready 8 emptyInner (initial (productEnc.encode emptyInner)) :=
    ⟨rfl,initial_slice _,by decide,by decide,by decide,by decide,by decide⟩
  have run := time.executesSlice ok (by decide)
  have eq : mul emptyInner = ⟨2,2,0⟩ := by
    apply congrArg (Table.mk 2 2)
    ext i j
    rw [Matrix.mul_apply]
    have : IsEmpty (Fin emptyInner.n) := inferInstanceAs (IsEmpty (Fin 0))
    exact Finset.sum_of_isEmpty _
  rw [eq] at run
  exact run

example : ∃ t, ExecutesSlice (M := real) 8 (program.program 16)
    (.initList (.inl 0) (productEnc.encode rectangle))
    [.inl 1,.inl 1,.inl 1,.inr 23] t ∧ t ≤ 77 := by
  have ok : ready 8 rectangle (initial (productEnc.encode rectangle)) :=
    ⟨rfl,initial_slice _,by decide,by decide,by decide,by decide,by decide⟩
  have run := time.executesSlice ok (by decide)
  have h : (Matrix.of fun _ => ![2,3] : Mat 1 2) * (Matrix.of fun i _ => (![4,5] : Vec 2) i : Mat 2 1)
      = (Matrix.of fun _ _ => 23 : Mat 1 1) := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    norm_num
  have eq : mul rectangle = ⟨1,1,fun _ _ => 23⟩ := congrArg (Table.mk 1 1) h
  rw [eq] at run
  exact run

end
end MatrixAlgorithms.Dense.Product
