module

public import Algorithms.Machine.Memory.Footprint
public import CslibFrontier.Computability.GenericRAM.Function

/-! Budgeted flat executions, including their working storage on every
prefix. Charge the full remaining budget on a fault or timeout. -/
@[expose] public section
namespace RAMLib.Clock
open Cslib.GenericRAM

variable {M : Model} {r n fuel : ℕ} {k : M.Config} {p : Program M r} {s t : State M r}

def spent (k : M.Config) (p : Program M r) (fuel : ℕ) (s : State M r) : ℕ :=
  match run k p fuel s with
  | none => fuel
  | some (_,j) => j

theorem spent_le (k : M.Config) (p : Program M r) (fuel : ℕ) (s : State M r) :
    spent k p fuel s ≤ fuel := by
  induction fuel generalizing s with
  | zero => exact le_rfl
  | succ f ih =>
    unfold spent
    rw [run_succ]
    cases step k p s
    · next t =>
      have bound := ih t
      unfold spent at bound
      cases h : run k p f t <;> simp [h] at bound ⊢
      exact bound
    · exact Nat.succ_pos _
    exact le_rfl

theorem spent_eq {v : M.Value} (h : Executes k p s v n) (le : n ≤ fuel) :
    spent k p fuel s = n := by
  unfold spent
  rw [run_mono h.run_eq le]

/-- Storage measured in distinct changed cells relative to the input.
This includes any temporary tables that are restored before halt. -/
def Space (k : M.Config) (p : Program M r) (fuel : ℕ) (s : State M r) (cells : ℕ) : Prop :=
  ∀ j ≤ fuel, ∀ t, Runs k p s t j →
    ∃ W : Finset M.Address, W.card ≤ cells ∧ Frame Set.univ (↑W) s.data t.data

private theorem step_space (h : Next k p s t) :
    ∃ W : Finset M.Address, W.card ≤ 1 ∧ Frame Set.univ (↑W) s.data t.data := by
  unfold Next step at h
  split at h
  · split at h
    · contradiction
    · next o _ =>
      split at h
      · next x hx =>
        unfold Outcome.continue at h
        split at h
        · cases h
          have work : Exec k (.op o) s.data x 1 := .op hx
          obtain ⟨R,W,bound,fr,_⟩ := Footprint.exists_of_exec work
          exact ⟨W,by omega,fr⟩
        contradiction
      contradiction
    · unfold Outcome.continue at h
      split at h
      · cases h; exact ⟨∅,by simp,Frame.refl _⟩
      contradiction
    · split at h
      · unfold Outcome.continue at h
        split_ifs at h <;> cases h <;> exact ⟨∅,by simp,Frame.refl _⟩
      contradiction
    split at h <;> contradiction
  contradiction

theorem prefix_space (h : Runs k p s t n) :
    ∃ W : Finset M.Address, W.card ≤ n ∧ Frame Set.univ (↑W) s.data t.data := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact ⟨∅,by simp,Frame.refl _⟩
  | hhead h _ ih =>
    obtain ⟨U,small,a⟩ := step_space h
    obtain ⟨V,bound,b⟩ := ih
    refine ⟨U ∪ V,(Finset.card_union_le U V).trans (by omega),?_⟩
    simpa using a.union b

theorem space (k : M.Config) (p : Program M r) (fuel : ℕ) (s : State M r) :
    Space k p fuel s fuel := by
  intro j le t h
  obtain ⟨W,bound,fr⟩ := prefix_space h
  exact ⟨W,bound.trans le,fr⟩

end RAMLib.Clock
