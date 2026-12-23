import Applications.Discrepancy.Rounding.Freeze.Data

/-! Read one active coordinate, form its absolute value and compare
strictly. The signed coordinate remains available for freezing. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

def inspect : Prog :=
  .seq (loadAt 5 7 1 3) <| .seq (.op (.alu .neg 6 ![5])) <|
  .seq (takeMax 6 5) (.op (.alu .add 6 ![6,17]))

def hit : Cond Q 48 := .test .lt ![20,6]

theorem inspect_spec (h : Ready s k n i) (room : 2+i < 2^w) (cell : s.mem (2+i) = .inr x) :
    ∃ t, Exec w inspect s t 6 ∧ Ready t k n i ∧ t.regs 5 = .inr x ∧
      hit.eval w t = some (decide (1 < |x| + dt k)) ∧ t.mem = s.mem := by
  let a := ((s.set 7 (.inl (2+i))).set 5 (.inr x)).set 6 (.inr (-x))
  obtain ⟨d,go,out,f⟩ := takeMax_spec (s := a) (a := 6) (b := 5) (x := -x) (y := x) w rfl rfl
  rw [max_comm,← abs_eq_max_neg] at out
  have add := exec_add (dst := 6) (w := w) (b := 17) (y := dt k) out
    ((f.reg _ (by decide)).trans h.step)
  have run : Exec w inspect s _ 6 :=
    thenDo 4 (exec_loadFieldAt h.src h.idx room cell) <|
    thenDo 3 (exec_neg (x := x) rfl) (go.seq add)
  have g := Frame.scratch run.within {5,6,7} (by decide)
  refine ⟨_,run,⟨(g.reg _ (by decide)).trans h.zero,(g.reg _ (by decide)).trans h.src,
    (g.reg _ (by decide)).trans h.len,(g.reg _ (by decide)).trans h.idx,
    (g.reg _ (by decide)).trans h.val,(g.reg _ (by decide)).trans h.one,
    (g.reg _ (by decide)).trans h.step,(g.reg _ (by decide)).trans h.unit,
    (g.reg _ (by decide)).trans h.nil,(g.reg _ (by decide)).trans h.neg⟩,
    f.reg 5 (by decide),lt_eval w ((g.reg 20 (by decide)).trans h.unit) rfl,g.mem_eq⟩

end
end MatrixDiscrepancy.Algorithm.Near
