import Applications.Discrepancy.Projection.Matrix.Gram

/-! The three products share one inverse. Scratch after the
weighted transpose is released before forming the last product. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def products : Prog := .seq transpose (.seq gram combine)
def productsCost (k d : ℕ) := transCost k d+(gramCost k d+combineCost k d)

theorem products_spec (h : Space w p q k d) (g : Locations s p q k d)
    (mat : ArrayAt s w q (flat M)) (weights : ArrayAt s w 1 v) :
    let L := weighted M v
    ∃ t, Exec w products s t (productsCost k d) ∧ High s t ∧
      ArrayAt t w (matrixPtr p k d) (flat (L*(M*L)⁻¹*M)) ∧
      ∀ j, j < p → t.mem j = s.mem j := by
  obtain ⟨a,trans,fa,L,untouched⟩ := transpose_spec h g.toSources mat weights
  have eq : p ≤ gramPtr p k d := Nat.le_add_right ..
  obtain ⟨c,make,fc,inv,left,old⟩ := gram_spec h (g.keep fa)
    (untouched.array mat (Or.inl h.packed)) L
  have prev (j : ℕ) (hj : j < p) : c.mem j = s.mem j :=
    (old _ (hj.trans_le eq)).trans (untouched _ (Or.inl hj))
  have rows : ArrayAt c w q (flat M) :=
    ⟨mat.fit,fun i => (prev _ (by have := h.packed; omega)).trans (mat.cell i)⟩
  obtain ⟨t,last,ft,out,mem⟩ := combine_spec h (g.keep (fa.trans fc)) rows left inv
  exact ⟨_,trans.seq (make.seq last),fa.trans (fc.trans ft),out,
    fun j hj => (mem j hj).trans (prev j hj)⟩

def delta : Prog := lift (Rational.block Elimination.delta)

theorem delta_spec {x y : Fin d} (fit : d < 2^w) (row : s.regs 9 = .inl x.val)
    (col : s.regs 17 = .inl y.val) :
    ∃ t, Exec w delta s t 3 ∧ t.regs 8 = .inr ((1 : Matrix (Fin d) (Fin d) ℚ) x y) ∧
      Frame {8} ∅ s t := by
  obtain ⟨u,run,val,_⟩ := Elimination.delta_spec (s := Rational.data (view s)) (i := x) (k := y)
    fit (MatrixAlgorithms.Rational.cast_word (s := view s) row) (MatrixAlgorithms.Rational.cast_word (s := view s) col)
  obtain ⟨c,call,rfl⟩ := Rational.reflectExec run
  have exec : Exec w delta s (Registers.merge bank s c) 3 := Registers.exec bank call
  refine ⟨_,exec,(Registers.read bank s c 8).trans (Rational.injective (val.trans ?_)),
    Frame.scratch exec.within _ (by decide)⟩
  by_cases e : x = y <;> simp [Matrix.one_apply,Rational.value,e]

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
