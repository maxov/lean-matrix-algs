import Applications.Discrepancy.Projection.Matrix.Work
import Applications.Discrepancy.Projection.Theory.ColumnScan

/-! Test an entire projected column via the two precomputed products.
The kernel check is the sum of squared residuals. It requires no rank
or positivity assumptions on the supplied data. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def total (x : Fin n → ℚ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, if h : j < n then x ⟨j,h⟩ else 0

@[simp] theorem total_zero (x : Fin n → ℚ) : total x 0 = 0 := by simp [total]

theorem total_step (x : Fin n → ℚ) (j : Fin n) :
    total x (j.val+1) = total x j.val + x j := by simp [total,Finset.sum_range_succ]

@[simp] theorem total_end (x : Fin n → ℚ) : total x n = ∑ j, x j := by
  simp [total,← Fin.sum_univ_eq_sum_range]

def peak (x : Fin d → ℚ) (i : ℕ) :=
  (insert 0 ((Finset.univ.filter (fun j : Fin d => j.val < i)).image fun j => |x j|)).max'
    (Finset.insert_nonempty _ _)

@[simp] theorem peak_zero (x : Fin d → ℚ) : peak x 0 = 0 := by simp [peak]

theorem peak_step (x : Fin d → ℚ) (j : Fin d) :
    peak x (j.val+1) = max (peak x j.val) |x j| := by
  have eq : Finset.univ.filter (fun i : Fin d => i.val < j.val+1) =
      insert j (Finset.univ.filter (fun i : Fin d => i.val < j.val)) := by
    ext; simp; omega
  unfold peak
  simp only [eq,Finset.image_insert,Finset.insert_comm (0 : ℚ) |x j|]
  rw [Finset.max'_insert _ _ (Finset.insert_nonempty _ _),max_comm]

@[simp] theorem peak_end (x : Fin d → ℚ) : peak x d = maxAbs x := by
  simp [peak,maxAbs]

def test (r g y : ℚ) : Prop := 0 < g ∧ ¬ 0 < r ∧ ¬ g/32 < y

def residual (J : Matrix (Fin n) (Fin d) ℚ) (P : Matrix (Fin d) (Fin d) ℚ) (c : Fin d) :=
  ∑ j, (J*P) j c * (J*P) j c

theorem test_iff (J : Matrix (Fin n) (Fin d) ℚ) (v : Fin d → ℚ)
    (E P : Matrix (Fin d) (Fin d) ℚ) (c : Fin d) :
    test (residual J P c) (weight v (P.col c)) (P.col c ⬝ᵥ (E *ᵥ P.col c)) ↔
      passes J v E (P.col c) = true := by
  have eq : ¬ 0 < residual J P c ↔ J *ᵥ P.col c = 0 := by
    have pos (j : Fin n) (_ : j ∈ Finset.univ) := mul_self_nonneg ((J*P) j c)
    have le := Finset.sum_nonneg pos
    rw [not_lt,show residual J P c ≤ 0 ↔ residual J P c = 0 from ⟨fun h => le_antisymm h le,fun h => h.le⟩,residual,Finset.sum_eq_zero_iff_of_nonneg pos]
    simp [funext_iff,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.col]
  rw [test,eq,not_lt,passes_iff]
  exact ⟨fun ⟨h,f,g⟩ => ⟨fun z => by rw [z] at h; simp [weight] at h,f,h,g⟩,
    fun ⟨_,f,h,g⟩ => ⟨h,f,g⟩⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
