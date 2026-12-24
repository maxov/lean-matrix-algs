import Algorithms.Solvers.SDP.Theory.Repair
import Algorithms.Solvers.SDP.Theory.Separation
import Algorithms.Solvers.Ellipsoid.Theory.Complete

/-! A rational bound on the variation of a pencil. An entrywise sum
avoids both square roots and spectral computations in the algorithm. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d n : ℕ} {x z : Fin d → ℝ} {r δ : ℝ}

def mass (A : Block n ℚ) : ℚ := ∑ i, ∑ j, |A i j|

theorem mass_nonneg (A : Block n ℚ) : 0 ≤ mass A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coord_square (v : Fin n → ℝ) (i : Fin n) : v i ^ 2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem quad_mass (A : Block n ℚ) (v : Fin n → ℝ) :
    |v ⬝ᵥ A.map (Rat.castHom ℝ) *ᵥ v| ≤ (mass A : ℝ) * (v ⬝ᵥ v) := by
  have le (i j : Fin n) : |v i * v j| ≤ v ⬝ᵥ v := by
    rw [abs_le]
    constructor <;> nlinarith [coord_square v i,coord_square v j,
      sq_nonneg (v i + v j),sq_nonneg (v i - v j)]
  unfold mass
  push_cast
  change |∑ i, v i * (∑ j, (A i j : ℝ) * v j)| ≤ _
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [show v i * (↑(A i j) * v j) = (A i j : ℝ) * (v i * v j) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (le i j) (abs_nonneg _)

theorem trace_mass (A : Block n ℚ) {Y : Block n ℝ} {S : ℝ}
    (bound : ∀ i j, |Y i j| ≤ S) :
    |(Y * A.map (Rat.castHom ℝ)).trace| ≤ S * (mass A : ℝ) := by
  unfold mass
  push_cast
  simp only [trace,diag_apply,Matrix.mul_apply,map_apply,Rat.coe_castHom,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => S * |(A i j : ℝ)|)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg _)

theorem shift_mass (A : Block n ℚ) (sym : Aᵀ = A) :
    (A.map (Rat.castHom ℝ) + (mass A : ℝ) • (1 : Block n ℝ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · simp [IsHermitian,conjTranspose_eq_transpose_of_trivial,← transpose_map,sym]
  rw [star_trivial,add_mulVec,dotProduct_add,Matrix.smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul]
  exact neg_le_iff_add_nonneg.mp (abs_le.mp (quad_mass A v)).1

namespace Pencil

def weight (P : Pencil d n) : ℚ := ∑ i, mass (P.coeff i)

theorem weight_nonneg (P : Pencil d n) : 0 ≤ P.weight :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

def Margin (P : Pencil d n) (r : ℝ) (x : Fin d → ℝ) :=
  (P.value x - r • (1 : Block n ℝ)).PosSemidef

theorem margin_zero (P : Pencil d n) : P.Margin 0 x ↔ P.Feasible x := by
  simp [Margin,Feasible]

variable {P : Pencil d n}

theorem Margin.mix {s a b : ℝ} (hx : P.Margin r x) (hz : P.Margin s z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1) :
    P.Margin (a*r+b*s) (a • x + b • z) := by
  rw [Margin,value_mix _ _ _ sum,add_smul,mul_smul,mul_smul,add_sub_add_comm,
    ← smul_sub,← smul_sub]
  exact (PosSemidef.smul hx ha).add (PosSemidef.smul hz hb)

private theorem drift (P : Pencil d n) (hd : 0 ≤ δ) (diff : InBox δ (x-z))
    (v : Fin n → ℝ) :
    |v ⬝ᵥ (P.value x - P.value z) *ᵥ v| ≤ δ * P.weight * (v ⬝ᵥ v) := by
  rw [value,value,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,
    sum_mulVec,dotProduct_sum,weight,Rat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (diff i) (quad_mass _ _) (abs_nonneg _) hd

theorem Margin.perturb (h : P.Margin r z) (hd : 0 ≤ δ) (diff : InBox δ (x-z))
    (small : δ * P.weight ≤ r) : P.Feasible x := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · simp [IsHermitian,conjTranspose_eq_transpose_of_trivial,P.value_symm]
  have a := (abs_le.mp (P.drift hd diff v)).1
  rw [Matrix.sub_mulVec,dotProduct_sub] at a
  have b := PosSemidef.dotProduct_mulVec_nonneg h v
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul] at b
  have vv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial]
  linarith only [a,b,mul_le_mul_of_nonneg_right small vv]

end Pencil

namespace System

def Margin (L : System d) (r : ℝ) (z : Fin d → ℝ) :=
  ∀ B ∈ L, B.pencil.Margin r z

def weight (L : System d) := 1 + (L.map (fun B => B.pencil.weight)).sum

theorem weight_pos (L : System d) : 0 < weight L := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (List.sum_nonneg ?_)
  simp only [List.forall_mem_map]
  exact fun B _ => B.pencil.weight_nonneg

theorem Margin.ball {L : System d} (h : Margin L r z) (hr : 0 < r)
    (diff : (x-z) ⬝ᵥ (x-z) ≤ (r / weight L)^2) : Feasible L x := by
  have hp : 0 < (weight L : ℝ) := Rat.cast_pos.mpr (weight_pos L)
  have vp := (div_pos hr hp).le
  intro B hB
  apply (h B hB).perturb vp
  · intro i
    exact abs_le_of_sq_le_sq ((coord_square (x-z) i).trans diff) vp
  · have small : B.pencil.weight ≤ weight L := by
      unfold weight
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      have mem : B.pencil.weight ∈ L.map (fun C => C.pencil.weight) := List.mem_map_of_mem hB
      refine List.single_le_sum ?_ _ mem
      simp only [List.forall_mem_map]
      exact fun C _ => C.pencil.weight_nonneg
    exact (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr small) vp).trans_eq
      (div_mul_cancel₀ _ hp.ne')

end System
end MatrixAlgorithms.SDP
