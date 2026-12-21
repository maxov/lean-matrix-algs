module

public import CslibFrontier.Computability.Program.Map

/-! Reflect an execution through a state embedding. This converse to
`Exec.map` constructs a final state over the smaller domain.
Partial transitions require agreement on failure too. -/
public section
namespace RAMLib
open Cslib.Program

theorem reflect_map {I J : InstructionSet} {op : I.Op → J.Op} {test : I.Test → J.Test}
    {state : J.Data → I.Data}
    (hop : ∀ o x, I.eval o (state x) = (J.eval (op o) x).map state)
    (yes : ∀ c x, I.Holds c (state x) → J.Holds (test c) x)
    (no : ∀ c x, I.Rejects c (state x) → J.Rejects (test c) x)
    {p : Code I.Op I.Test} {x : J.Data} {y : I.Data} {n : ℕ}
    (h : Exec I p (state x) y n) : ∃ t, Exec J (p.map op test) x t n ∧ state t = y := by
  generalize eq : state x = s at h
  induction h generalizing x with
  | skip => exact ⟨_,.skip,eq⟩
  | @op o s u e =>
    subst s
    obtain ⟨t,run,ht⟩ := Option.map_eq_some_iff.mp ((hop o x).symm.trans e)
    exact ⟨t,.op run,ht⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_,l,mid⟩ := ih₁ eq
    obtain ⟨_,r,rfl⟩ := ih₂ mid
    exact ⟨_,.seq l r,rfl⟩
  | branch_pos b _ ih =>
    obtain ⟨_,run,rfl⟩ := ih eq
    subst_vars
    exact ⟨_,.branch_pos (yes _ _ b) run,rfl⟩
  | branch_neg b _ ih =>
    obtain ⟨_,run,rfl⟩ := ih eq
    subst_vars
    exact ⟨_,.branch_neg (no _ _ b) run,rfl⟩
  | loop_exit b =>
    subst_vars
    exact ⟨_,.loop_exit (no _ _ b),rfl⟩
  | loop_iter b _ _ ih₁ ih₂ =>
    obtain ⟨_,l,mid⟩ := ih₁ eq
    obtain ⟨_,r,rfl⟩ := ih₂ mid
    subst_vars
    exact ⟨_,.loop_iter (yes _ _ b) l r,rfl⟩
  | loopUntil_exit b =>
    subst_vars
    exact ⟨_,.loopUntil_exit (yes _ _ b),rfl⟩
  | loopUntil_iter b _ _ ih₁ ih₂ =>
    obtain ⟨_,l,mid⟩ := ih₁ eq
    obtain ⟨_,r,rfl⟩ := ih₂ mid
    subst_vars
    exact ⟨_,.loopUntil_iter (no _ _ b) l r,rfl⟩

end RAMLib
end
