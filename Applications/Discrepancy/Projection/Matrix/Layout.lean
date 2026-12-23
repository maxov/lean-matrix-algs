import Applications.Discrepancy.Projection.Matrix.Space
import Applications.Discrepancy.Projection.Theory.Run

/-! Install all addresses using the selected row count, including
zero for an empty basis. Only the three matrix products reuse low
registers for their own setup. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin n) (Fin k) ℚ}
    {v : Fin d → ℚ}

def layout : Prog :=
  .seq (.op (.alu .wordMul 8 ![27,31])) <| .seq (.op (.alu .wordMul 9 ![31,31])) <|
  .seq (.op (.alu .wordAdd 35 ![33,8])) <| .seq (.op (.alu .wordAdd 36 ![35,9])) <|
  .seq (.op (.alu .wordAdd 37 ![36,9])) <| .seq (.op (.alu .wordAdd 38 ![37,8])) <|
  .seq (.op (.const 10 (.word 3))) (.op (.alu .wordAdd 38 ![38,10]))

theorem layout_spec (h : Space w p q k d) (g : Sources s p q k d) :
    ∃ t, Exec w layout s t 8 ∧ Locations t p q k d ∧ t.mem = s.mem := by
  have fit := h.out
  unfold matrixPtr prodPtr at fit
  have left := h.leftEnd
  refine ⟨_,thenDo 7 (exec_wordMul g.cols g.rows h.cols h.dim (by omega)) <|
    thenDo 6 (exec_wordMul (i := k) (j := k) (by exact g.rows) (by exact g.rows)
      h.dim h.dim h.inv.fits.2.1) <|
    thenDo 5 (exec_wordAdd (u := p) (v := d*k) (by exact g.dst) rfl left) <|
    thenDo 4 (exec_wordAdd (u := gramPtr p k d) (v := k*k) rfl rfl h.gramEnd) <|
    thenDo 3 (exec_wordAdd (u := invPtr p k d) (v := k*k) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := prodPtr p k d) (v := d*k) rfl rfl h.prod) <|
    thenDo 1 (exec_word (by omega : 3 < 2^w))
      (exec_wordAdd (u := prodPtr p k d+d*k) (v := 3) rfl rfl (by unfold prodPtr; omega)),
    ⟨⟨g.one,g.cols,g.src,g.rows,g.dst⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

def weighted (A : Matrix (Fin k) (Fin d) ℚ) (v : Fin d → ℚ) :=
  Matrix.of (fun x i => A i x / v x)

theorem projection_formula (J : Matrix (Fin n) (Fin d) ℚ) (v : Fin d → ℚ) :
    let M := packedRows J (select J).1
    let L := weighted M v
    projection J v = 1-L*(M*L)⁻¹*M := by
  intro M L
  have eq : L = Matrix.of (fun x i => (v x)⁻¹ * M i x) := by
    ext x i
    simp [L,weighted,div_eq_mul_inv,mul_comm]
  rw [eq]
  simp only [projection,projectionData,Elimination.read_store,rationalInverse_eq]
  rfl

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
