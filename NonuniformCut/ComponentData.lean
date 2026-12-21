import NonuniformCut.ComponentPass
import NonuniformCut.ScoreInput
import NonuniformCut.ScoreOutput

/-! A working row after both weight arrays. Registers 8 and 9 are the
two possible values of an indicator. -/
namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic SC.Component
open MatrixAlgorithms.Dense

variable {n w r : ℕ} {s d : State} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)}

structure Layout (s : State) (w r : ℕ) (C D : Fin n → Fin n → ℚ) : Prop
    extends Weights s w 3 (second n) C D where
  base : s.regs 0 = .inl 0
  ptr : s.regs 4 = .inl r
  zero : s.regs 8 = .inr 0
  unit : s.regs 9 = .inr 1
  sep : scores n ≤ r
  room : r+n < 2^w

theorem saved {c : Block} {b : ℕ} (run : ExecWithin w c s d b) (i : Fin 28)
    (test : c.ops.all (fun o => decide (Frame.destination o ≠ some i))) :
    d.regs i = s.regs i :=
  Frame.reg_of_untouched run i fun o ho => of_decide_eq_true (List.all_eq_true.mp test o ho)

theorem Layout.keep (h : Layout s w r C D) {c : Block} {b : ℕ} (run : ExecWithin w c s d b)
    (test : c.ops.all (fun o => (Frame.destination o).all fun i => decide (10 ≤ i)))
    (mem : ∀ a < r, d.mem a = s.mem a) : Layout d w r C D := by
  have eq (i : Fin 28) (hi : i < 10) : d.regs i = s.regs i := by
    apply Frame.reg_of_untouched run
    intro o ho e
    have a := List.all_eq_true.mp test o ho
    simp [e,hi.not_ge] at a
  have sep := h.sep
  unfold scores second at sep
  refine ⟨⟨(eq 1 (by decide)).trans h.one,(eq 2 (by decide)).trans h.size,
    (eq 5 (by decide)).trans h.cap,(eq 6 (by decide)).trans h.dem,(eq 7 (by decide)).trans h.len,
    ⟨h.cs.fit,fun i => (mem _ (by omega)).trans (h.cs.cell i)⟩,
    ⟨h.ds.fit,fun i => (mem _ (by unfold second; omega)).trans (h.ds.cell i)⟩⟩,
    (eq 0 (by decide)).trans h.base,(eq 4 (by decide)).trans h.ptr,
    (eq 8 (by decide)).trans h.zero,(eq 9 (by decide)).trans h.unit,h.sep,h.room⟩

theorem Layout.row (h : Layout s w r C D) (a : ArrayAt s w r (indicator S)) :
    Row s w 3 (second n) r C D (indicator S) := ⟨h.toWeights,h.ptr,a⟩

def mark : Block := storeAt 9 19 4 12

theorem mark_spec (h : Layout s w r C D) (a : ArrayAt s w r (indicator S))
    (y : Fin n) (idx : s.regs 12 = .inl y.val) :
    ∃ d, Exec w mark s d 2 ∧ ArrayAt d w r (indicator (insert y S)) ∧
      ∀ i < r, d.mem i = s.mem i := by
  have fit := h.room
  refine ⟨_,exec_storeFieldAt h.ptr idx (by omega) (by decide) h.unit,
    ⟨fit,?_⟩,fun i hi => Function.update_of_ne (by omega : i ≠ r+y.val) _ _⟩
  intro i
  by_cases eq : i = y
  · subst i
    simp [Data.write,indicator]
  · have ne : r+i.val ≠ r+y.val := by simpa [Fin.ext_iff] using eq
    simp only [Data.write,Data.set,Function.update_of_ne ne,a.cell]
    simp [indicator,eq]

end SC.Scores.Component
