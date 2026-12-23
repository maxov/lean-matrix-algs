import Applications.Discrepancy.Projection.Matrix.Minus
import Algorithms.Matrix.RowMajor.Backfill

/-! The output is the full weighted projector, including when the
selector found no independent row. All data below the workspace survive. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def applyBasis : Prog := .seq layout (.seq products subtract)
def applyCost (k d : ℕ) := 8+(productsCost k d+subCost d)

theorem apply_spec (h : Space w p q k d) (g : Sources s p q k d)
    (mat : ArrayAt s w q (flat M)) (weights : ArrayAt s w 1 v) :
    let L := weighted M v
    ∃ t, Exec w applyBasis s t (applyCost k d) ∧ Locations t p q k d ∧
      ArrayAt t w (matrixPtr p k d) (flat (1-L*(M*L)⁻¹*M)) ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  obtain ⟨a,init,loc,mem⟩ := layout_spec h g
  obtain ⟨c,form,keep,data,rest⟩ := products_spec h loc (mat.keep mem) (weights.keep mem)
  have lc := loc.keep keep
  obtain ⟨t,run,f,out,last⟩ := subtract_spec h.cols lc.one lc.cols lc.mat data
  have le : p ≤ matrixPtr p k d := by unfold matrixPtr prodPtr invPtr gramPtr; omega
  exact ⟨_,init.seq (form.seq run),lc.keep f,out,fun j hj =>
    (last j (Or.inl (hj.trans_le le))).trans ((rest j hj).trans (congrFun mem j))⟩

def project : Prog := .seq choose applyBasis

abbrev rowCount (J : Matrix (Fin n) (Fin d) ℚ) := (select J).1.card
abbrev matrixBase (b : ℕ) (J : Matrix (Fin n) (Fin d) ℚ) :=
  matrixPtr (workBase b n d) (rowCount J) d

def projectCost (n d k : ℕ) := 10+loopCost n d+applyCost k d

theorem project_spec (l : Layout w p b n d) (h : Args s p b n d)
    (mat : ArrayAt s w p (flat J)) (weights : ArrayAt s w 1 v)
    (sp : Space w (workBase b n d) (start b n) (rowCount J) d) (sep : 1+d ≤ b) :
    ∃ t, ExecWithin w project s t (projectCost n d (rowCount J)) ∧
      Locations t (workBase b n d) (start b n) (rowCount J) d ∧
      ArrayAt t w (matrixBase b J) (flat (projection J v)) ∧
      ∀ j, j < b → t.mem j = s.mem j := by
  obtain ⟨a,selectRows,g⟩ := choose_spec l h mat
  have src : Sources a (workBase b n d) (start b n) (rowCount J) d :=
    ⟨g.head.one,g.head.cols,g.head.dest,g.cur.size,g.head.tmp⟩
  obtain ⟨t,run,regs,data,rest⟩ := apply_spec sp src g.rows (v := v)
    ⟨weights.fit,fun i => (g.other _ (Or.inl (by omega))).trans (weights.cell i)⟩
  rw [projection_formula]
  exact ⟨_,selectRows.seq run.within,regs,data,fun j hj =>
    (rest _ (by unfold workBase start; omega)).trans (g.other j (Or.inl (by omega)))⟩

def header : Backfill 48 := ⟨38,25,27,27,10,by decide⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
