module

public import Algorithms.Machine.Rational.Transfer
public import Algorithms.Machine.Program.Reflect

/-! Run a verified real block on rational memory, retaining the exact
cost and the complete final state. This is the converse to `exec` on
the image of the rational embedding. -/
@[expose] public section
namespace RAMLib.Algebraic.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {r w n : ℕ} {p : Code real r} {x : Data (ordered ℚ) r} {y : Data real r}

def block (p : Code real r) : Code (ordered ℚ) r := p.map op test

@[simp] theorem block_size (p : Code real r) : (block p).size = p.size :=
  Cslib.Program.Code.size_map ..

theorem reflectExec (h : Exec w p (data x) y n) :
    ∃ t, Exec w (block p) x t n ∧ data t = y := by
  refine reflect_map (I := instructionSet (M := real) w r)
    (J := instructionSet (M := ordered ℚ) w r) (op := op) (test := test)
    (state := data) (eval_lower w) ?_ ?_ h
  all_goals exact fun c s e => (test_lower w c s).symm.trans e

theorem reflectWithin (h : ExecWithin w p (data x) y n) :
    ∃ t, ExecWithin w (block p) x t n ∧ data t = y := by
  obtain ⟨k,le,run⟩ := h
  obtain ⟨t,exec,rfl⟩ := reflectExec run
  exact ⟨_,⟨_,le,exec⟩,rfl⟩

end
end RAMLib.Algebraic.Rational
end
