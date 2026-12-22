module

public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured
public import Algorithms.Machine.Memory.Frame

/-! Two-instruction conditional moves on an algebraic RAM with a total order. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

abbrev ordered (K : Type*) [Field K] [LinearOrder K] :=
  model K (fun x y => some (decide (x < y)))

variable {K : Type*} [Field K] [LinearOrder K] {r w : ℕ} {s : Data (ordered K) r}
    {a b : Fin r} {x y : K}

theorem lt_eval (w : ℕ) (hx : s.regs a = .inr x) (hy : s.regs b = .inr y) :
    (Cond.test (M := ordered K) .lt ![a,b]).eval w s = some (decide (x < y)) := by
  simp [Cond.eval, ordered, model, admissible, evalTest, Fin.forall_fin_two, hx, hy]

/-- Both outcomes cost two instructions, including the jump on false. -/
def replaceIf (test : Cond (ordered K) r) (dst src : Fin r) : Code (ordered K) r :=
  .branch test (.op (.copy dst src)) .skip

theorem replaceIf_spec {p : Prop} [Decidable p] {test : Cond (ordered K) r}
    (hx : s.regs a = .inr x) (hy : s.regs b = .inr y)
    (h : test.eval w s = some (decide p)) :
    ∃ t, Exec w (replaceIf test a b) s t 2 ∧ t.regs a = .inr (if p then y else x) ∧
      Frame {a} ∅ s t := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    refine ⟨s.set a (.inr y), .branch_pos (n := 1) ?_ (.op ?_), by simp [Data.set], Frame.set ..⟩
    · exact h.trans (by simp [hp])
    · change (Op.copy (M := ordered K) a b).eval w s = _
      simp [Op.eval, ordered, model, Data.move, admissible, hy]
  · rw [ite_eq_right hp]
    exact ⟨s, .branch_neg (n := 0) (h.trans (by simp [hp])) .skip, hx, Frame.refl _⟩

def takeMin (a b : Fin r) : Code (ordered K) r := replaceIf (.test .lt ![b,a]) a b
def takeMax (a b : Fin r) : Code (ordered K) r := replaceIf (.test .lt ![a,b]) a b

theorem takeMin_spec (w : ℕ) (hx : s.regs a = .inr x) (hy : s.regs b = .inr y) :
    ∃ t, Exec w (takeMin a b) s t 2 ∧ t.regs a = .inr (min x y) ∧ Frame {a} ∅ s t := by
  rw [show min x y = if y < x then y else x by split <;> order]
  apply replaceIf_spec hx hy
  simp [Cond.eval, ordered, model, admissible, evalTest, Fin.forall_fin_two, hx, hy]

theorem takeMax_spec (w : ℕ) (hx : s.regs a = .inr x) (hy : s.regs b = .inr y) :
    ∃ t, Exec w (takeMax a b) s t 2 ∧ t.regs a = .inr (max x y) ∧ Frame {a} ∅ s t := by
  rw [show max x y = if x < y then y else x by split <;> order]
  apply replaceIf_spec hx hy
  simp [Cond.eval, ordered, model, admissible, evalTest, Fin.forall_fin_two, hx, hy]

end RAMLib.Algebraic
