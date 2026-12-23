import Applications.Discrepancy.Projection.Columns.Layout

/-! Compute both products in disjoint arrays, then call the
short-circuiting scan on the resulting columns. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def products : Prog := .seq (multiply 28 38 39 26 27 27) (multiply 29 38 40 27 27 27)

theorem products_spec (h : Space w p n d) (g : Head s p n d)
    (mat : ArrayAt s w (src d) (flat J)) (weights : ArrayAt s w 1 v)
    (energy : ArrayAt s w (energyBase n d) (flat E)) (proj : ArrayAt s w p (flat P)) :
    ∃ t, Exec w products s t (mulCost n d d+mulCost d d d) ∧
      Inputs t w p (jp p d) (ep p n d) J v E P ∧ t.regs 41 = .inl (resultBase p n d+3) := by
  have fit := h.room
  have sep := h.sep
  unfold endPtr resultBase ep at fit
  have pre : base n d ≤ jp p d := sep.trans (Nat.le_add_right ..)
  unfold base energyBase afterRows src at pre
  have hd : d < 2^w := by omega
  have one : 1 < 2^w := by omega
  obtain ⟨a,e₁,k,x,f⟩ := multiply_spec (l₁ := 28) (l₂ := 38) (dest := 39) (outer := 26)
    (mid := 27) (inner := 27) (by decide) g.src g.ptr g.ker g.rows g.cols g.cols mat proj
    h.rows hd hd (by unfold src; omega) le_rfl (by omega) h.terms one
  obtain ⟨t,e₂,l,y,z⟩ := multiply_spec (l₁ := 29) (l₂ := 38) (dest := 40) (outer := 27)
    (mid := 27) (inner := 27) (by decide) ((k 29 (by decide)).trans g.cost)
    ((k 38 (by decide)).trans g.ptr) ((k 40 (by decide)).trans g.energy)
    ((k 27 (by decide)).trans g.cols) ((k 27 (by decide)).trans g.cols)
    ((k 27 (by decide)).trans g.cols)
    (f.array energy (Or.inl (by unfold energyBase afterRows src; omega)))
    (f.array proj (Or.inl le_rfl)) hd hd hd (by unfold ep energyBase afterRows src; omega)
    (Nat.le_add_right (jp p d) _) (by unfold ep; omega) h.cube one
  have u := k.trans l
  exact ⟨_,e₁.seq e₂,⟨(u 25 (by decide)).trans g.one,(u 26 (by decide)).trans g.rows,
    (u 27 (by decide)).trans g.cols,(u 38 (by decide)).trans g.ptr,
    (u 39 (by decide)).trans g.ker,(u 40 (by decide)).trans g.energy,
    z.array (f.array proj (Or.inl le_rfl)) (Or.inl (Nat.le_add_right (jp p d) _)),
    z.array x (Or.inl le_rfl),y,
    z.array (f.array weights (Or.inl (by omega))) (Or.inl (by unfold ep; omega)),h.rows⟩,
    (u 41 (by decide)).trans g.dst⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
