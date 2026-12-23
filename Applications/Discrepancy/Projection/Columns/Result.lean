import Applications.Discrepancy.Projection.Columns.Output

/-! Complete the search from the three matrices and the weights,
including all tests through the first success. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def run : Prog := .seq search (.seq (dest.program divide) write)
def runCost (n d k len : ℕ) := (4+loopTime n d k)+(normTime len+6)

theorem run_spec (h : Inputs s w p q r J v E P) (out : s.regs 41 = .inl (b+3))
    (sep : p+d*d ≤ b+3) (fit : b+3+d < 2^w) :
    let z := scanAux J v E P (List.finRange d)
    ∃ t, ExecWithin w run s t (runCost n d z.2 (length z.1)) ∧
      slice 41 encoding w (pack z.2 z.1) t ∧
      ∀ j x, z.1 = some (j,x) → z.2 = j.val+1 ∧ x = normalize (P.col j) := by
  obtain ⟨a,go,g⟩ := search_spec h out
  obtain ⟨u,divide,data,keep⟩ := normalize_spec g sep fit
  have get (i : Fin 48) (hi : 18 ≤ i) {x : ℕ} (val : a.regs i = .inl x) :=
    (keep i hi).trans val
  obtain ⟨t,put,result⟩ := write_spec (b := b) (get 25 (by decide) g.one)
    (get 41 (by decide) g.out) (get 43 (by decide) g.count) (get 44 (by decide) g.info.1)
    (get 46 (by decide) g.info.2) data (g.le.trans_lt h.hd)
  refine ⟨_,go.seq (divide.seq put).within,result,?_⟩
  intro j x eq
  have hit := g.hit
  rw [eq] at hit
  exact ⟨hit.2.2.2.2.2,hit.2.2.2.2.1⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
