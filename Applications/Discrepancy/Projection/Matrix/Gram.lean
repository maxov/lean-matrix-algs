import Applications.Discrepancy.Projection.Matrix.Scale

/-! Build and invert the weighted Gram matrix. The weighted transpose
survives both calls for reuse in the final product. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def gram : Prog := .seq (multiply 30 33 35 31 27 31) invertGram

def gramCost (k d : ℕ) := mulCost k d k+(5+Elimination.invTime k)

theorem gram_spec {L : Matrix (Fin d) (Fin k) ℚ} (h : Space w p q k d)
    (g : Locations s p q k d) (mat : ArrayAt s w q (flat M)) (left : ArrayAt s w p (flat L)) :
    ∃ t, Exec w gram s t (gramCost k d) ∧ High s t ∧
      ArrayAt t w (invPtr p k d) (flat (M*L)⁻¹) ∧ ArrayAt t w p (flat L) ∧
      ∀ j, j < gramPtr p k d → t.mem j = s.mem j := by
  have sep := h.packed.trans (Nat.le_add_right p (d*k))
  obtain ⟨a,form,keep,out,rest⟩ := multiply_spec (by decide) g.src g.dst g.gram
    g.rows g.cols g.rows mat left h.dim h.cols h.dim sep le_rfl h.gramEnd h.gram h.unit
  have u := g.keep keep
  obtain ⟨t,inv,f,data,away⟩ := invert_spec u.one u.rows u.gram u.inv out h.inv h.unit
  have mem (j : ℕ) (hj : j < gramPtr p k d) : t.mem j = s.mem j :=
    (away _ (Or.inl (by unfold invPtr; omega))).trans (rest _ (Or.inl hj))
  exact ⟨_,form.seq inv,keep.trans f,data,⟨left.fit,fun i =>
    (mem _ (by unfold gramPtr; omega)).trans (left.cell i)⟩,mem⟩

def combine : Prog := .seq (multiply 33 36 37 27 31 31) (multiply 37 30 38 27 31 27)

def combineCost (k d : ℕ) := mulCost d k k+mulCost d k d

theorem combine_spec {L : Matrix (Fin d) (Fin k) ℚ} {I : Matrix (Fin k) (Fin k) ℚ}
    (h : Space w p q k d) (g : Locations s p q k d) (mat : ArrayAt s w q (flat M))
    (left : ArrayAt s w p (flat L)) (inv : ArrayAt s w (invPtr p k d) (flat I)) :
    ∃ t, Exec w combine s t (combineCost k d) ∧ High s t ∧
      ArrayAt t w (matrixPtr p k d) (flat (L*I*M)) ∧ ∀ j, j < p → t.mem j = s.mem j := by
  have sep : p+d*k ≤ prodPtr p k d := by unfold prodPtr invPtr gramPtr; omega
  have le := h.packed.trans ((Nat.le_add_right ..).trans sep)
  obtain ⟨a,first,keep,out,rest⟩ := multiply_spec (by decide) g.dst g.inv g.prod
    g.cols g.rows g.rows left inv h.cols h.dim h.dim sep le_rfl h.prod h.productFit h.unit
  have u := g.keep keep
  have endPtr : prodPtr p k d+d*k ≤ matrixPtr p k d := Nat.le_add_right ..
  have dst := le.trans ((Nat.le_add_right ..).trans endPtr)
  obtain ⟨t,second,f,data,away⟩ := multiply_spec (by decide) u.prod u.src u.mat
    u.cols u.rows u.cols out (rest.array mat (Or.inl le)) h.cols h.dim h.cols
    endPtr dst h.out h.product h.unit
  exact ⟨_,first.seq second,keep.trans f,data,fun j hj =>
    (away j (Or.inl (by omega))).trans (rest j (Or.inl (by omega)))⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
