import Applications.Discrepancy.Projection.Columns.Load

/-! Share the projected coordinate between the two quadratic forms
and the infinity norm. No division is needed during accumulation. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def add : Prog :=
  .seq (.op (.alu .mul 10 ![8,9])) <| .seq (.op (.alu .add 16 ![16,10])) <|
  .seq (.op (.alu .mul 10 ![8,8])) <| .seq (.op (.alu .mul 10 ![11,10])) <|
  .seq (.op (.alu .add 15 ![15,10])) <| .seq (.op (.alu .neg 9 ![8])) <|
  .seq (takeMax 8 9) (takeMax 18 8)

theorem add_spec {x y z f g h : ℚ} (w : ℕ)
    (u : s.regs 8 = .inr x) (v : s.regs 9 = .inr y) (wt : s.regs 11 = .inr z)
    (first : s.regs 15 = .inr f) (second : s.regs 16 = .inr g) (prior : s.regs 18 = .inr h) :
    ∃ t, Exec w add s t 10 ∧ t.regs 15 = .inr (f+z*x^2) ∧ t.regs 16 = .inr (g+x*y) ∧
      t.regs 18 = .inr (max h |x|) := by
  let l := (((((s.set 10 (.inr (x*y))).set 16 (.inr (g+x*y))).set 10 (.inr (x*x))).set
    10 (.inr (z*(x*x)))).set 15 (.inr (f+z*(x*x)))).set 9 (.inr (-x))
  obtain ⟨a,absRun,ax,fa⟩ := takeMax_spec (s := l) (a := 8) (b := 9) (x := x) (y := -x)
    w (by exact u) rfl
  obtain ⟨t,run,out,ft⟩ := takeMax_spec (a := 18) (x := h) w
    ((fa.reg 18 (by decide)).trans (by exact prior)) ax
  rw [sq,abs_eq_max_neg]
  refine ⟨_,thenDo 9 (exec_mul u v) <|
    thenDo 8 (exec_add (x := g) (y := x*y) (by exact second) rfl) <|
    thenDo 7 (exec_mul (x := x) (y := x) (by exact u) (by exact u)) <|
    thenDo 6 (exec_mul (x := z) (y := x*x) (by exact wt) rfl) <|
    thenDo 5 (exec_add (x := f) (y := z*(x*x)) (by exact first) rfl) <|
    thenDo 4 (exec_neg (x := x) (by exact u)) (absRun.seq run),?_,?_,out⟩
  · exact (ft.reg 15 (by decide)).trans ((fa.reg 15 (by decide)).trans rfl)
  · exact (ft.reg 16 (by decide)).trans ((fa.reg 16 (by decide)).trans rfl)

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
