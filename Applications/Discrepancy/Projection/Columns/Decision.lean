import Applications.Discrepancy.Projection.Columns.Eval

/-! A zero weight or nonzero residual rejects the candidate.
The energy comparison accepts equality. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def accept : Prog := .seq (.op (.copy 42 27)) <| .seq (.op (.const 44 (.word 1))) (.op (.copy 46 27))
def reject : Prog := .op (.copy 42 43)

def decideColumn : Prog :=
  .branch (.test .lt ![19,15])
    (.branch (.test .lt ![19,17]) reject
      (.branch (.test .lt ![21,16]) reject accept)) reject

theorem accept_run (h : Values s J v E P c) (yes : passes J v E (P.col c) = true)
    (run : Exec w accept s t 3) : ExecWithin w decideColumn s t 8 := by
  obtain ⟨hg,hr,hy⟩ := (test_iff J v E P c).mpr yes
  exact .branch_pos ((lt_eval w h.zero h.mass).trans (by simp [hg])) <|
    .branch_neg ((lt_eval w h.zero h.res).trans (by simp [hr])) <|
    .branch_neg ((lt_eval w h.limit h.cost).trans (by simp [hy])) run.within

theorem reject_run (h : Values s J v E P c) (no : passes J v E (P.col c) = false)
    (run : Exec w reject s t 1) : ExecWithin w decideColumn s t 8 := by
  by_cases hg : 0 < weight v (P.col c)
  · refine .branch_pos ((lt_eval w h.zero h.mass).trans (by simp [hg])) ?_
    by_cases hr : 0 < residual J P c
    · exact .branch_pos ((lt_eval w h.zero h.res).trans (by simp [hr]))
        (run.within.mono (by decide))
    · have hy : weight v (P.col c)/32 < P.col c ⬝ᵥ (E *ᵥ P.col c) := by
        by_contra nh
        have := (test_iff J v E P c).mp ⟨hg,hr,nh⟩
        simp [no] at this
      exact .branch_neg ((lt_eval w h.zero h.res).trans (by simp [hr])) <|
        .branch_pos ((lt_eval w h.limit h.cost).trans (by simp [hy])) (run.within.mono (by decide))
  · exact .branch_neg ((lt_eval w h.zero h.mass).trans (by simp [hg])) (run.within.mono (by decide))

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
