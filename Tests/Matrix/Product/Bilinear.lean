import Algorithms.Matrix.Dense.Bilinear
import Algorithms.Matrix.Sparse.Bilinear

/-! Empty dimensions and duplicate entries on the assembled programs.
Only the input prefix and zero register are specified. -/
namespace MatrixAlgorithms.Bilinear
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
noncomputable section

variable {s : D} {w : ℕ}

example (m : ℕ) (y : Vec m) (wide : 8 ≤ w)
    (h : ready Dense.enc Dense.Input.m w ⟨⟨m,0,0,0⟩,y⟩ s) :
    ∃ t, ExecutesSlice (M := real) w ((program denseMV).program 5) ⟨0,s⟩ [.inr 0] t ∧
      t ≤ 20*m+24 := by
  have pc := lt_of_lt_of_le (by decide : (program denseMV).size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨t,run,cost⟩ := (time dense_spec).executesSlice h pc
  simp [target, denseImage] at run
  exact ⟨t,run,by simp only [denseCost] at cost; omega⟩

example (n : ℕ) (x : Vec n) (wide : 8 ≤ w)
    (h : ready Dense.enc Dense.Input.m w ⟨⟨0,n,0,x⟩,0⟩ s) :
    ∃ t, ExecutesSlice (M := real) w ((program denseMV).program 5) ⟨0,s⟩ [.inr 0] t ∧
      t ≤ 24 := by
  have pc := lt_of_lt_of_le (by decide : (program denseMV).size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨t,run,cost⟩ := (time dense_spec).executesSlice h pc
  simp [target, denseImage] at run
  exact ⟨t,run,by simpa [denseCost] using cost⟩

def duplicates : Input sparseRows :=
  ⟨⟨⟨1,1,2,⟨fun _ => 0,fun _ => 0,fun _ => 3⟩⟩,fun _ => 2⟩,fun _ => 5⟩

theorem duplicateResult : target (rows := sparseRows) sparseImage duplicates = 60 := by
  change dotProduct (fun _ : Fin 1 => (5 : ℝ))
    (Matrix.mulVec (COO.mk (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => (0 : Fin 1))
      (fun _ => 3)).matrix (fun _ => 2)) = 60
  norm_num [dotProduct, Fin.sum_univ_one, COO.mul_apply, Fin.sum_univ_two]

example (h : ready COO.enc sparseRows 8 duplicates s) :
    ∃ t, ExecutesSlice (M := real) 8 ((program sparseMV).program 5) ⟨0,s⟩ [.inr 60] t ∧
      t ≤ 78 := by
  have run := (time sparse_spec).executesSlice h (by decide)
  rw [duplicateResult, encField_encode] at run
  exact run

end
end MatrixAlgorithms.Bilinear
