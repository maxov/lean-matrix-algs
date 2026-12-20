module

public import CslibFrontier.Computability.GenericRAM.Structured
public import Mathlib.Data.Set.Basic

/-!
# Register and memory preservation

Frames describe agreement at exit. A program can use temporary storage and restore it.
The sets of allowed changes work for any address type, including models with no ordering
on addresses.
-/

@[expose] public section

namespace RAMLib

open Cslib.GenericRAM

variable {M : Model} {r : ℕ}

/-- Registers outside `R` and memory cells outside `W` keep their entry values. -/
structure Frame (R : Set (Fin r)) (W : Set M.Address) (s t : Data M r) : Prop where
  reg : ∀ i ∉ R, t.regs i = s.regs i
  mem : ∀ a ∉ W, t.mem a = s.mem a

namespace Frame

variable {R S : Set (Fin r)} {W V : Set M.Address} {s t u : Data M r}

/-- Unchanged data satisfies any frame. -/
theorem refl (s : Data M r) : Frame R W s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A caller may allow more changes than the program needs. -/
theorem mono (h : Frame R W s t) (regs : R ⊆ S) (cells : W ⊆ V) : Frame S V s t :=
  ⟨fun i hi => h.reg i (fun h => hi (regs h)), fun a ha => h.mem a (fun h => ha (cells h))⟩

/-- Successive calls can reuse the same scratch. -/
theorem trans (h : Frame R W s t) (g : Frame R W t u) : Frame R W s u :=
  ⟨fun i hi => (g.reg i hi).trans (h.reg i hi), fun a ha => (g.mem a ha).trans (h.mem a ha)⟩

/-- Combining frames requires no disjointness between the two scratch areas. -/
theorem union (h : Frame R W s t) (g : Frame S V t u) : Frame (R ∪ S) (W ∪ V) s u :=
  (h.mono Set.subset_union_left Set.subset_union_left).trans
    (g.mono Set.subset_union_right Set.subset_union_right)

/-- A register update leaves every memory cell and every other register alone. -/
theorem set (s : Data M r) (i : Fin r) (v : M.Value) : Frame {i} ∅ s (s.set i v) :=
  ⟨fun _ hj => Function.update_of_ne hj _ _, fun _ _ => rfl⟩

/-- A store leaves every register and every other memory cell alone. -/
theorem write (s : Data M r) (a : M.Address) (v : M.Value) : Frame ∅ {a} s (s.write a v) :=
  ⟨fun _ _ => rfl, fun _ hb => Function.update_of_ne hb _ _⟩

/-- With no memory changes allowed the entire memory function is preserved. -/
theorem mem_eq (h : Frame R ∅ s t) : t.mem = s.mem :=
  funext fun a => h.mem a (by simp)

/-- Infer memory preservation from Frontier's syntactic store check for a bounded run. -/
theorem of_no_store {k : M.Config} {p : Code M r} {n : ℕ}
    (run : ExecWithin k p s t n) (hs : ∀ a b, Op.store a b ∉ p.ops) :
    Frame Set.univ ∅ s t := by
  obtain ⟨_, _, he⟩ := run
  exact ⟨fun _ hi => (hi (Set.mem_univ _)).elim,
    fun a _ => congrFun (Exec.mem_eq_of_no_store he hs) a⟩

end Frame
end RAMLib

namespace RAMLib.Frame
open Cslib.GenericRAM

variable {M : Model} {r : ℕ}

/-- The register written by an operation, if any. -/
def destination : Op M r → Option (Fin r)
  | .const d _ | .copy d _ | .alu _ d _ | .load d _ => some d
  | .store _ _ => none

/-- Check the syntactic destinations once to keep a register live across
arbitrary loop counts and branches. -/
theorem reg_of_untouched {k : M.Config} {p : Code M r} {n : ℕ} {s t : Data M r}
    (run : ExecWithin k p s t n) (i : Fin r)
    (safe : ∀ o ∈ p.ops, destination o ≠ some i) : t.regs i = s.regs i := by
  obtain ⟨_, _, exec⟩ := run
  refine Cslib.Program.Exec.invariant_ops (I := instructionSet k r)
    (fun d : Data M r => d.regs i = s.regs i) exec ?_ rfl
  intro o ho x y step eq
  specialize safe o ho
  change o.eval k x = some y at step
  cases o with
  | store a src =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp step
    split at h <;> cases h; exact eq
  | const d c | alu _ d _ | load d _ | copy d _ =>
    have ne : i ≠ d := fun e => safe (congrArg some e.symm)
    simp only [Op.eval, Option.bind_eq_some_iff] at step
    try obtain ⟨_, _, step⟩ := step
    first | unfold Data.put at step | unfold Data.move at step
    split at step <;> cases step
    exact (Function.update_of_ne ne _ _).trans eq

end RAMLib.Frame
