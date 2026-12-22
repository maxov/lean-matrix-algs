module

public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Algebraic.Function

/-!
# From negation to a complete program on Frontier's exact-real RAM

The inner block negates register 1 and saves it at address zero.
The uniform program also loads the input from memory and halts with a pointer.
-/

@[expose] public section
namespace RAMLib.Algebraic.Negation

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

noncomputable section

def input : Rep real 2 ℝ :=
  fun _ x s => s.regs 0 = .inl 0 ∧ s.regs 1 = .inr x

def output : Rep real 2 ℝ :=
  fun _ x t => t.mem 0 = .inr x ∧ t.regs 1 = .inr x

def negate : Code real 2 := .op (.alu .neg 1 (fun _ => 1))
def save : Code real 2 := .op (.store 0 1)

theorem negate_spec : Realizes negate input input Neg.neg (fun _ => 1) (Frame {1} ∅) := by
  apply Realizes.iff_wp.mpr
  rintro w x s ⟨ptr, val⟩
  refine Cslib.Program.WP.op (y := s.set 1 (.inr (-x))) ?_ ⟨le_rfl, ?_, Frame.set ..⟩
  · change (Op.alu (M := real) .neg 1 (fun _ => 1)).eval w s = _
    simp [Op.eval, real, model, evalOp, admissible, val, Data.put]
  · simp [input, Data.set, Function.update, ptr]

theorem save_spec : Realizes save input output id (fun _ => 1) (Frame ∅ {0}) := by
  rintro w x s ⟨ptr, val⟩
  have run := Exec.store (k := w) (x := s) (addr := 0) (src := 1) (a := 0)
    (by simp [real, model, address, ptr]) (by simp [real, model, admissible, val])
  refine ⟨_, run.within, ?_, Frame.write ..⟩
  simp [output, Data.write, val]

theorem both : Realizes (.seq negate save) input output Neg.neg (fun _ => 2)
    (Frame {1} {0}) := by
  simpa using negate_spec.compFrame save_spec

section Tutorial

open RAMLib.Algebraic

-- 1. Specify the answer independently of instruction order or register choices.
def opposite (x : ℝ) : ℝ := -x

-- 2. The input is one cell. The accumulator can contain anything at entry.
def entry : Rep real 2 ℝ := fun _ x s => s.regs 0 = .inl 0 ∧ s.mem 0 = .inr x

theorem load_spec : Realizes (.op (.load 1 0)) entry input id (fun _ => 1)
    (Frame {1} ∅) := by
  rintro w x s ⟨ptr, cell⟩
  exact ⟨_, (exec_read (dst := 1) ptr cell (Nat.two_pow_pos w) rfl).within,
    ⟨ptr, rfl⟩, Frame.set ..⟩

-- 3. Use the reusable scalar store to obtain a readable output slice.
def program : Code real 2 := .seq (.seq (.op (.load 1 0)) negate) save

theorem program_spec : Realizes program entry (slice 0 encReal) opposite
    (fun _ => 3) (Frame {1} {0}) := by
  simpa using!
    (load_spec.compFrame negate_spec).compFrame (storeScalar 0 1)

-- 4. All labels fit in two bits. The input condition holds on initList.
-- The fourth instruction halts, returning the pointer in register 0.
theorem opposite_work : RealComputableInO opposite (fun _ => 1) := by
  apply program_spec.work (k := 2) (c := 4) (by decide) (by decide) (by decide)
  · intro x w _ _
    change entry w x (State.initList (M := real) (.inl 0) (encReal.encode x)).data
    rw [encField_encode]
    exact ⟨rfl, rfl⟩
  · intro x
    exact le_rfl

end Tutorial

end
end RAMLib.Algebraic.Negation
