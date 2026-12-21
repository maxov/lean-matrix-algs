module

import RAMLib.Algebraic.Arithmetic
import RAMLib.Algebraic.Array
import RAMLib.Algebraic.Function
import RAMLib.Algebraic.Scan
import RAMLib.GenericRAM.Registers

/-!
# From negation to a complete program on Frontier's exact-real RAM

The inner block negates register 1 and saves it at address zero.
The uniform program also loads the input from memory and halts with a pointer.
-/

namespace RAMLib.Regression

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

-- Storing the value already present leaves the whole state unchanged.
-- A write confinement check must still count the store.
example {s : Data real 2} {w : ℕ} {x : ℝ} (h : input w x s) (same : s.mem 0 = .inr x) :
    Exec (M := real) w save s s 1 ∧ ¬ WritesIn (M := real) w save s ∅ := by
  obtain ⟨ptr,val⟩ := h
  have run := Exec.store (k := w) (x := s) (addr := 0) (src := 1) (a := 0)
    (by simp [real, model, address, ptr]) (by simp [real, model, admissible, val])
  have eq : s.write 0 (s.regs 1) = s := by
    rw [val,←same]
    simp [Data.write]
  rw [eq] at run
  refine ⟨run,?_⟩
  simp [WritesIn,AtOps,save,writeAllowed,real,model,address,ptr]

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

-- Embed the two-register block in the odd registers of a four-register caller.
def oddSlots : Fin 2 ↪ Fin 4 :=
  ⟨fun i => ⟨2*i.val+1,by omega⟩,fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

example : Realizes (Registers.rename oddSlots (.seq negate save)) (Registers.onRegs oddSlots input)
    (Registers.onRegs oddSlots output) Neg.neg (fun _ => 2) (Frame {3} {0}) := by
  simpa [Set.image_singleton,show oddSlots 1 = 3 by rfl] using Registers.realizes oddSlots both

-- Reversing the calls loses the pointer guarantee in the intermediate representation.
#guard_msgs (drop info) in
#check_failure save_spec.compFrame negate_spec

-- The absence of stores suffices for memory preservation, even without an input contract.
example {w n : ℕ} {s t : Data real 2} (h : ExecWithin (M := real) w negate s t n) :
    t.mem = s.mem :=
  (Frame.of_no_store h (by simp [negate])).mem_eq

-- The frame lets a caller keep an arbitrary live cell across the computation.
example (w : ℕ) (x : ℝ) (s : Data real 2) (h : input w x s) :
    ∃ t, ExecWithin w (.seq negate save) s t 2 ∧ t.mem 0 = .inr (-x) ∧ t.mem 1 = s.mem 1 := by
  obtain ⟨t, run, result, frame⟩ := both w x s h
  exact ⟨t, run, result.1, frame.mem 1 (by simp)⟩

-- The preserved pointer and the returned value meet the input contract of a second call.
example : Realizes (.seq negate save) input input Neg.neg (fun _ => 5) (Frame {1} {0}) := by
  apply Realizes.mono (T := fun _ => 2) _ (fun _ => by decide)
  exact both.view fun _ _ _ _ hs ht frame => ⟨(frame.reg 0 (by simp)).trans hs.1, ht.2⟩

def start (x : ℝ) : Data real 2 :=
  (Data.init (M := real) (r := 2) (.inl 0) (fun _ => .inl 0)).set 1 (.inr x)

-- A concrete entry state witnesses the precondition for every x. Two bits suffice
-- for all control labels, and the assembled program pays one more step for halt.
example (x : ℝ) : ∃ n, Executes (M := real) 2 (Code.program (.seq negate save) 1)
    ⟨0, start x⟩ (.inr (-x)) n ∧ n ≤ 3 := by
  apply both.executes (a := x) (show input 2 x (start x) from ⟨rfl, rfl⟩) 1
  · intro i hi
    change i ≤ 2 at hi
    exact decide_eq_true (show i < 2^2 by omega)
  · exact fun _ h => h.2
  · rfl

-- Neither instruction can be omitted from the time bound.
example : ¬ Realizes (.seq negate save) input output Neg.neg (fun _ => 1) (Frame {1} {0}) := by
  intro h
  obtain ⟨_, ⟨n, hn, he⟩, _⟩ := h 2 0 (start 0) ⟨rfl, rfl⟩
  let middle := (start 0).set 1 (.inr (-0))
  have exactRun : Exec (M := real) 2 (.seq negate save) (start 0)
      (middle.write 0 (.inr (-0))) (1 + 1) :=
    .seq (y := middle) (.op rfl) (.op rfl)
  exact (by decide : ¬ 1 + 1 ≤ 1) ((he.unique exactRun).2 ▸ hn)

-- The initial cell contains a word. Writing a real changes it even when x = 0.
example : ¬ Realizes (.seq negate save) input output Neg.neg (fun _ => 2) (Frame {1} ∅) := by
  intro h
  obtain ⟨_, _, result, frame⟩ := h 2 0 (start 0) ⟨rfl, rfl⟩
  have bad : (Sum.inl 0 : ℕ ⊕ ℝ) = .inr (-0) := (frame.mem 0 (by simp)).symm.trans result.1
  contradiction

-- Dropping the pointer precondition permits a real zero as the address. The store faults.
example : ¬ Realizes save (fun _ x s => s.regs 1 = .inr x) output id (fun _ => 1)
    (Frame ∅ {0}) := by
  intro h
  let s : Data real 2 := Data.init (.inr 0) (fun _ => .inl 0)
  obtain ⟨t, ⟨n, _, he⟩, _⟩ := h 2 0 s rfl
  change Cslib.Program.Exec (instructionSet (M := real) 2 2) (.op (.store 0 1)) s t n at he
  cases he with
  | op ho =>
    change none = some t at ho
    contradiction

open RAMLib.Algebraic

-- An empty scan never attempts its body, even if the body would fault.
example (body : Code real 2) (w : ℕ) (s : Data real 2) (h : s.regs 0 = .inl 0) :
    ∃ t, ExecWithin w (.loop (belowLength 0 0) body) s t 2 ∧ t = s := by
  obtain ⟨t, run, ht, _⟩ := scan (body := body) (b := 0) 0 0 (Nat.two_pow_pos w)
    (fun i t => t = s ∧ i = 0) (by rintro i t ⟨rfl, rfl⟩; exact ⟨h, h⟩)
    ⟨rfl, rfl⟩ (by intro i _ _ hi; omega)
  exact ⟨t, run, ht⟩

-- Address 3 is the last representable address at width 2. The index is also the
-- destination, and the temporary can overwrite the base after calculating the address.
example {s : Data real 2} (x : ℝ) (a : s.regs 0 = .inl 2) (i : s.regs 1 = .inl 1)
    (v : s.mem 3 = .inr x) :
    Exec (M := real) 2 (loadAt 1 0 0 1) s ((s.set 0 (.inl 3)).set 1 (.inr x)) 2 :=
  exec_loadFieldAt a i (by decide) v

example (x : ℝ) : evalOp (K := ℝ) .div ![.inr x, .inr 0] = none := by
  simp [evalOp]

/-- Stop immediately on zero. Positive counts pay for one checked subtraction
and both control instructions per iteration. -/
def counter : Rep real 3 ℕ := fun w n s =>
  n < 2^w ∧ s.regs 0 = .inl 0 ∧ s.regs 1 = .inl 1 ∧ s.regs 2 = .inl n

example : Realizes (.loop (belowLength 0 2) (.op (.alu .wordSub 2 ![2,1])))
    counter counter (fun _ => 0) (fun n => 3*n + 2) (Frame {2} ∅) := by
  apply Realizes.loop (next := fun n => n-1) (cost := fun _ => 1)
    (fun n => decide (0 < n)) (fun _ => 0) (fun n => 3*n)
  · rintro w n s ⟨fit, z, _, count⟩
    exact belowLength_eval fit (Nat.zero_le _) z count
  · rintro w n s ⟨⟨fit, z, one, count⟩, h⟩
    have pos := of_decide_eq_true h
    exact ⟨_,(exec_wordSub count one fit pos).within,
      ⟨(Nat.sub_le n 1).trans_lt fit, z, one, rfl⟩, Frame.set ..⟩
  · intro n h; have := of_decide_eq_true h; omega
  · exact fun _ _ => rfl
  · intro n h; have := of_decide_eq_false h; omega
  · exact Frame.refl
  · exact fun _ _ _ => Frame.trans

end
end RAMLib.Regression
