module

public import CslibFrontier.Computability.GenericRAM.Structured
public import CslibFrontier.Computability.Program.WP

/-!
# Verified implementations on Frontier's Generic RAM

A block implements a mathematical function on every state described by its input
representation. The same execution witnesses the output, the instruction bound
and the relation between the entry and exit states. The program is fixed before
the configuration and input are chosen.
-/

@[expose] public section

namespace RAMLib

open Cslib.GenericRAM

/-- A representation can describe live registers and memory while leaving scratch arbitrary. -/
abbrev Rep (M : Model) (r : ℕ) (α : Type*) := M.Config → α → Data M r → Prop

variable {M : Model} {r : ℕ} {α β : Type*}

/-- A contract for a structured block. The caller must establish the input representation.
The budget excludes the final halt, which is added by `Realizes.executes`. -/
def Realizes (p : Code M r) (A : Rep M r α) (B : Rep M r β)
    (f : α → β) (T : α → ℕ) (F : Data M r → Data M r → Prop) : Prop :=
  ∀ k a s, A k a s →
    ∃ t, ExecWithin k p s t (T a) ∧ B k (f a) t ∧ F s t

/-- Give Lean the remaining instruction count when elaborating a nested sequence.
The first block determines the intermediate state by unification. -/
theorem thenDo {c b : Code M r} {s y t : Data M r} {k : M.Config} {m : ℕ} (n : ℕ)
    (h : Exec k c s y m) (g : Exec k b y t n) : Exec k (.seq c b) s t (m+n) := h.seq g

/-- A zero instruction budget cannot change the data, even if the program
contains arbitrarily many nested sequences of empty blocks. -/
theorem zero_cost {I : Cslib.Program.InstructionSet} {p : Cslib.Program.Code I.Op I.Test}
    {s t : I.Data}
    (h : Cslib.Program.ExecWithin I p s t 0) : s = t := by
  obtain ⟨n,hn,run⟩ := h
  induction run with
  | skip => rfl
  | seq _ _ ih₁ ih₂ => exact (ih₁ (by omega)).trans (ih₂ (by omega))
  | _ => omega

namespace Realizes

variable {p : Code M r} {A : Rep M r α} {B : Rep M r β}
    {f : α → β} {T U : α → ℕ} {F G : Data M r → Data M r → Prop}

/-- Prove a contract with Frontier's weakest-precondition rules, or use it in a WP proof. -/
theorem iff_wp : Realizes p A B f T F ↔
    ∀ k a s, A k a s → Cslib.Program.WP (instructionSet k r) p s
      (fun t n => n ≤ T a ∧ B k (f a) t ∧ F s t) := by
  constructor
  · intro h k a s hs
    exact Cslib.Program.WP.call (h k a s hs) fun _ ht _ hn => ⟨hn, ht⟩
  · intro h k a s hs
    exact (h k a s hs).exists_execWithin

/-- Leaving the data unchanged implements the identity for any representation. -/
theorem skip (A : Rep M r α) : Realizes .skip A A id (fun _ => 0) Eq :=
  fun _ _ s hs => ⟨s, Cslib.Program.ExecWithin.skip, hs, rfl⟩

/-- Restrict the inputs, weaken the promised output and effects, and enlarge the budget. -/
theorem consequence {A' : Rep M r α} {B' : Rep M r β} (h : Realizes p A B f T F)
    (pre : ∀ k a s, A' k a s → A k a s) (post : ∀ k b t, B k b t → B' k b t)
    (time : ∀ a, T a ≤ U a) (frame : ∀ s t, F s t → G s t) :
    Realizes p A' B' f U G := by
  intro k a s hs
  obtain ⟨t, run, ht, hf⟩ := h k a s (pre k a s hs)
  exact ⟨t, run.mono (time a), post k _ t ht, frame s t hf⟩

/-- Enlarge the instruction budget pointwise. -/
theorem mono (h : Realizes p A B f T F) (time : ∀ a, T a ≤ U a) :
    Realizes p A B f U F :=
  h.consequence (fun _ _ _ => id) (fun _ _ _ => id) time (fun _ _ => id)

/-- Reinterpret the same final state, for instance to carry a preserved input through a call.
Any needed copy or change of storage must already be justified by the execution. -/
theorem view {γ : Type*} {C : Rep M r γ} {g : α → γ} (h : Realizes p A B f T F)
    (adapt : ∀ k a s t, A k a s → B k (f a) t → F s t → C k (g a) t) :
    Realizes p A C g T F := by
  intro k a s hs
  obtain ⟨t, run, ht, hf⟩ := h k a s hs
  exact ⟨t, run, adapt k a s t hs ht hf, hf⟩

/-- Return a register from the assembled program. The caller supplies a represented input,
valid control labels and a readable result. Frontier charges one instruction for halt. -/
theorem executes (h : Realizes p A B f T F) {k : M.Config} {a : α} {s : Data M r}
    (hs : A k a s) (out : Fin r) {v : M.Value}
    (hpc : ∀ i ≤ p.size, M.validPC k i = true)
    (read : ∀ t, B k (f a) t → t.regs out = v) (valid : M.validMove k v = true) :
    ∃ n, Executes k (p.program out) ⟨0, s⟩ v n ∧ n ≤ T a + 1 := by
  obtain ⟨t, ⟨n, hn, run⟩, ht, _⟩ := h k a s hs
  have result := read t ht
  refine ⟨n + 1, ?_, Nat.add_le_add_right hn 1⟩
  rw [← result] at valid ⊢
  exact Exec.executes run out hpc valid

end Realizes
end RAMLib
