import Applications.Discrepancy.Direction.Call

/-! The direction program realizes the unique projected branch
at every visited nonterminal state on the prescribed search. -/
namespace MatrixDiscrepancy
open Matrix RationalProjector RowSelect RowSelect.RAM RowSelect.RAM.Columns
open Cslib.GenericRAM
noncomputable section

variable {ι κ δ γ : Type} [Fintype ι] [Fintype κ] [Fintype δ]
    {n d r p b m : ℕ}

namespace Algorithm
namespace State

variable [DecidableEq δ] {goal : γ → Prop} (y : Algorithm.State δ goal p b)

def RunsDirection (v : y.Branch) : Prop :=
  let C := fun i => compMat (y.A i)
  let g := fun i => gap (y.A i) (y.x i) (y.r i) y.M
  let L := totL p C y.M g
  let J := trialJac v.X v.U p C y.M y.x y.r
  let weights : y.I ⊕ y.I → ℝ := Sum.elim (fun i => (1 + L (v.U i)) * y.r i)
    (fun i => (1 + L (v.U i)) * (4 / y.r i))
  let split : ((y.I ⊕ y.I) → ℝ) →ₗ[ℝ] ((y.I → ℝ) × (y.I → ℝ)) :=
    { toFun := fun z => (fun i => z (.inl i),fun i => z (.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  DirectionCall y.enum y.blocks (LinearMap.toMatrix' (J.comp split)) weights
    (directionCost (Sum.elim v.X v.U) y.M⁻¹ L p) (Sum.elim v.h v.u) (scanBudget b)

theorem Projected.call {v : y.Branch} (h : y.Projected m v) : y.RunsDirection v := by
  obtain ⟨z,scan,hh,hu⟩ := h.2.2.2
  have id : Sum.elim v.h v.u = z := by
    funext i
    cases i <;> simp [hh,hu]
  unfold RunsDirection
  rw [id]
  apply scan.call
  have le : Fintype.card y.I ≤ b := by have := y.size; omega
  rw [Fintype.card_sum]
  unfold scanBudget RowSelect.RAM.Columns.size units
  gcongr

end State

theorem Input.direction_run (a : Input n d r) {y : a.Space}
    (hy : StepCount.Visited (a.searcher a.pickColumn) (limit n d) a.initial y)
    (hd : y.done = false) :
    ∃ v, y.Projected (Input.degree n d r) v ∧ y.RunsDirection v ∧
      ∀ v', y.Projected (Input.degree n d r) v' → v' = v := by
  have hv : y.pot ≤ (limit n d : ℝ) :=
    (a.initial_rational.visited (parameters n d r) a.pickColumn a.start_le hy).1
  have h := a.directions hy hv hd
  exact ⟨_,h,h.call y,fun _ g => g.unique h⟩

end Algorithm

end
end MatrixDiscrepancy
