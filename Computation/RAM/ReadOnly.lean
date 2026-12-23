module
public import Computation.RAM.Access
public import Computation.RAM.Clock
import all CslibFrontier.Computability.GenericRAM.Structured

/-! If a block contains no stores, no prefix of its assembled program
changes memory. Even a partial execution uses zero extra memory cells. -/
@[expose] public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r n : ℕ} {k : M.Config} {p : Program M r} {s t : State M r}
    {c : Code M r}

private theorem preserve (no : ∀ a b, Instr.op (.store a b) ∉ p) (h : Next k p s t) :
    t.data.mem = s.data.mem := by
  unfold Next step at h
  split at h
  · split at h
    · contradiction
    · next o get =>
      split at h
      · next x hx =>
        unfold Outcome.continue at h
        split at h
        · cases h
          have work : Exec k (.op o) s.data x 1 := .op hx
          apply Exec.mem_eq_of_no_store work
          intro a b mem
          have eq : Op.store a b = o := by simpa using mem
          exact no a b (by rw [eq]; exact List.mem_of_getElem? get)
        contradiction
      contradiction
    · unfold Outcome.continue at h
      split at h
      · cases h; rfl
      contradiction
    · split at h
      · unfold Outcome.continue at h
        split_ifs at h <;> cases h <;> rfl
      contradiction
    split at h <;> contradiction
  contradiction

theorem readOnly.no_store (k : M.Config) (h : readOnly c) (out a b : Fin r) :
    Instr.op (.store a b) ∉ c.program out := by
  have good : ∀ i ∈ c.assemble 0, i ≠ Instr.op (.store a b) := by
    rw [Code.assemble_eq_flatMachine _ 0 k]
    refine (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine k) c 0
      (fun i => i ≠ Instr.op (.store a b)) ?_ ?_).mpr ?_
    · intro l e; cases e
    · intro t l e; cases e
    · intro o mem
      have ok := List.all_eq_true.mp h o mem
      cases o <;> simp_all
  intro mem
  rcases List.mem_append.mp mem with inCode|last
  · exact good _ inCode rfl
  simp at last

theorem readOnly.prefix {out : Fin r} (h : readOnly c) (path : Runs k (c.program out) s t n) :
    t.data.mem = s.data.mem := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rfl
  | hhead first _ ih => exact ih.trans (preserve (readOnly.no_store k h out) first)

theorem readOnly.space (h : readOnly c) (k : M.Config) (s : State M r) (out : Fin r) (fuel : ℕ) :
    Clock.Space k (c.program out) fuel s 0 := by
  intro j _ y path
  exact ⟨∅,by simp,fun _ hi => (hi trivial).elim,fun a _ => congrFun (readOnly.prefix h path) a⟩

end RAMLib
