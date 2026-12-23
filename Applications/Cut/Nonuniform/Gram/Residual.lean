import Applications.Cut.Nonuniform.Gram.Write

/-! Reuse the outer product loop with the saved column in both roles.
The reciprocal is already available when the matrix update starts. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def reduceCell : Block :=
  .seq (productCell 6) <| .seq (.op (.alu .mul 18 ![18,12])) <|
    .seq (loadAt 19 19 4 15) (.op (.alu .sub 18 ![19,18]))

def reduce : Block := (slots 5 4).program reduceCell

theorem reduce_spec (h : Header s n x.val) (data : TableAt s w A)
    (col : ArrayAt s w (column n) (fun y => A y x)) (inv : s.regs 12 = .inr (coeff A x)) :
    ∃ a, Exec w reduce s a (1+(n*n*(11+3+2)+2)) ∧ Low s a ∧ UnchangedOutside s a 3 (n*n) ∧
      TableAt a w (residual A x) := by
  apply table_spec (by decide) h.one h.len h.base data.fit (by decide)
  intro u a low idx rest
  have hdr := h.low low
  have fit := data.fit
  have cur := u.isLt
  have hu : u.val < 2^w := by omega
  have c := UnchangedOutside.array rest col (by unfold column; omega)
  obtain ⟨b,run,val,f⟩ := product_spec (src := 6) u (by decide) hdr hdr.col c c idx hu
  have q := (f.reg 12 (by decide)).trans ((low 12 (by decide)).trans inv)
  have read := (congrFun f.mem_eq _).trans ((rest (3+u.val) (by omega)).trans (data.cell u))
  let y := u.modNat
  let z := u.divNat
  have off := (f.reg 15 (by decide)).trans idx
  have base := (f.reg 4 (by decide)).trans hdr.base
  have step : ∃ e, Exec w reduceCell a e 11 ∧ e.regs 18 =
      .inr (A z y - A y x*A z x*coeff A x) :=
    ⟨_,run.seq <| thenDo 3 (exec_mul val q) <|
      thenDo 1 (exec_loadFieldAt (a := 3) (i := u.val) (by exact base) (by exact off)
        (by omega) (by exact read))
        (exec_sub (x := A z y) (y := A y x*A z x*coeff A x) rfl rfl),rfl⟩
  obtain ⟨e,step,out⟩ := step
  rw [mul_comm (A y x) (A z x),coeff,← div_eq_mul_inv] at out
  exact ⟨e,step,out,Frame.scratch step.within _ (by decide)⟩

end SC.GramRAM
