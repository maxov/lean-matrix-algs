import Applications.Discrepancy.Projection.Matrix.Calls

/-! Invert the weighted Gram block once. A singular input gets the
zero inverse, as in the mathematical projector on arbitrary weights. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin n) (Fin k) ℚ}
    {v : Fin d → ℚ}

def invertGram : Prog :=
  .seq (.op (.copy 1 25)) <| .seq (.op (.copy 14 31)) <|
  .seq (.op (.alu .wordMul 2 ![31,31])) <| .seq (.op (.copy 5 35)) <|
  .seq (.op (.copy 6 36)) (lift (Rational.block Elimination.inverse))

theorem invert_spec {M : Matrix (Fin k) (Fin k) ℚ} (one : s.regs 25 = .inl 1)
    (size : s.regs 31 = .inl k) (src : s.regs 35 = .inl p) (dst : s.regs 36 = .inl q)
    (mat : ArrayAt s w p (flat M)) (space : Elimination.Space w k p q) (unit : 1 < 2^w) :
    ∃ t, Exec w invertGram s t (5+Elimination.invTime k) ∧ High s t ∧
      ArrayAt t w q (flat M⁻¹) ∧ UnchangedOutside s t q (Elimination.scratch k) := by
  let x := ((((s.set 1 (.inl 1)).set 14 (.inl k)).set 2 (.inl (k*k))).set 5 (.inl p)).set 6 (.inl q)
  have keep : High s x := by
    intro i hi
    simp [x,Data.set,show i ≠ 6 by omega,show i ≠ 5 by omega,show i ≠ 2 by omega,
      show i ≠ 14 by omega,show i ≠ 1 by omega]
  obtain ⟨a,run,out,rest⟩ := MatrixAlgorithms.Rational.inverse_call (s := view x) (A := M)
    space rfl rfl rfl rfl rfl ⟨mat.fit,mat.cell⟩
  have hk := space.fits.1
  have ptr : p < 2^w := (Nat.le_add_right ..).trans_lt mat.fit
  have inv : q < 2^w := (Nat.le_add_right ..).trans_lt space.room
  rw [show 5+Elimination.invTime k = 1+(1+(1+(1+(1+Elimination.invTime k)))) by omega]
  exact ⟨_,(exec_copy one unit).seq <|
    (exec_copy (n := k) (by exact size) hk).seq <|
    (exec_wordMul (i := k) (j := k) (by exact size) (by exact size) hk hk space.fits.2.1).seq <|
    (exec_copy (n := p) (by exact src) ptr).seq <|
    (exec_copy (n := q) (by exact dst) inv).seq (Registers.exec bank run),
    keep.trans (high x a),⟨out.fit,out.cell⟩,rest⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
