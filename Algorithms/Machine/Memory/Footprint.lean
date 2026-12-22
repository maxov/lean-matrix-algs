module

public import Algorithms.Machine.Memory.Frame
public import Mathlib.Data.Finset.Card

/-! Memory footprints on GenericRAM. As in Frontier's WordRAM.Footprint, replay
preserves the register file and the exact time. Here the set of cells the caller
may disturb can be infinite. A store and a load each consume one instruction. -/

@[expose] public section

namespace RAMLib
open Cslib.GenericRAM

variable {M : Model} {r : ℕ} {k : M.Config} {s t : Data M r} {D : Set M.Address}

theorem Frame.regs_eq (h : Frame ∅ D s t) : t.regs = s.regs :=
  funext fun j => h.reg j (by simp)

/-- A footprint witnesses both preservation outside the writes and independence
from all initial memory outside the reads. Sets need not be minimal. -/
def Footprint (k : M.Config) (p : Code M r) (s t : Data M r) (n : ℕ)
    (R W : Finset M.Address) : Prop :=
  Frame Set.univ (↑W) s t ∧
    ∀ (D : Set M.Address) (s' : Data M r), Disjoint (↑R : Set M.Address) D →
      Frame ∅ D s s' → ∃ t', Exec k p s' t' n ∧ Frame ∅ D t t'

namespace Footprint

private theorem guard {s' : Data M r} (h : Frame ∅ D s s') {c : Cond M r} :
    c.eval k s' = c.eval k s := by
  cases c; simp [Cond.eval, h.regs_eq]

private theorem register {d : Fin r} {v : M.Value} {o : Op M r} {R : Finset M.Address}
    (eval : ∀ (D : Set M.Address) (s' : Data M r), Disjoint (↑R : Set M.Address) D →
      Frame ∅ D s s' → o.eval k s' = some (s'.set d v)) :
    Footprint k (.op o) s (s.set d v) 1 R ∅ := by
  refine ⟨⟨by simp, fun _ _ => rfl⟩, ?_⟩
  intro D s' hd hs
  exact ⟨_, .op (eval D s' hd hs), ⟨by simp [Data.set, hs.regs_eq], hs.mem⟩⟩

private theorem op {o : Op M r} (h : o.eval k s = some t) :
    ∃ R W, R.card + W.card ≤ 1 ∧ Footprint k (.op o) s t 1 R W := by
  cases o with
  | const d c | alu d' d args =>
    obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.mp h
    unfold Data.put at hp
    split at hp
    · cases hp
      refine ⟨∅, ∅, by simp, register ?_⟩
      intro D s' _ hs
      exact Option.bind_eq_some_iff.mpr ⟨v, by simpa only [hs.regs_eq] using hv,
        by simp [Data.put, *]⟩
    · contradiction
  | copy d a =>
    simp only [Op.eval, Data.move] at h
    split at h
    · cases h
      refine ⟨∅, ∅, by simp, register ?_⟩
      intro D s' _ hs
      simp [Op.eval, Data.move, hs.regs_eq, *]
    · contradiction
  | load d a =>
    obtain ⟨i, hi, hm⟩ := Option.bind_eq_some_iff.mp h
    unfold Data.move at hm
    split at hm
    · cases hm
      refine ⟨{i}, ∅, by simp, register ?_⟩
      intro D s' hd hs
      have hiD : i ∉ D := Set.disjoint_left.mp hd (by simp)
      simp [Op.eval, Data.move, hs.regs_eq, hs.mem i hiD, *]
    · contradiction
  | store a src =>
    obtain ⟨i, hi, hm⟩ := Option.bind_eq_some_iff.mp h
    split at hm
    · cases hm
      refine ⟨∅, {i}, by simp, ⟨by simp, fun j hj => Function.update_of_ne (by simpa using hj) _ _⟩,
        ?_⟩
      intro D s' _ hs
      refine ⟨s'.write i (s.regs src), .op ?_, ⟨by simp [Data.write, hs.regs_eq], ?_⟩⟩
      · change (Op.store a src).eval k s' = _
        simp [Op.eval, hs.regs_eq, *]
      · intro j hj
        by_cases eq : j = i <;> simp [Data.write, eq, hs.mem j hj]
    · contradiction

/-- At most one data cell is accessed per instruction. Repeated accesses and
untaken branches do not increase this bound. -/
theorem exists_of_exec {p : Code M r} {n : ℕ} (run : Exec k p s t n) :
    ∃ R W, R.card + W.card ≤ n ∧ Footprint k p s t n R W := by
  refine Cslib.Program.Exec.rec (I := instructionSet (M := M) k r)
    (motive := fun p s t n _ => ∃ R W, R.card + W.card ≤ n ∧ Footprint k p s t n R W)
    ?_ ?_ ?seq ?branch_pos ?branch_neg ?loop_exit ?loop_iter ?loopUntil_exit ?loopUntil_iter run
  · intro x; exact ⟨∅, ∅, by simp, Frame.refl _, fun _ _ _ hs => ⟨_, .skip, hs⟩⟩
  · intro o x y h; exact op h
  case branch_pos | branch_neg =>
    intro _ _ _ _ _ _ test _ ih
    obtain ⟨R, W, le, frame, replay⟩ := ih
    refine ⟨R, W, by omega, frame, ?_⟩
    intro D s' hd hs
    obtain ⟨t', run', ht⟩ := replay D s' hd hs
    first
      | exact ⟨_, .branch_pos ((guard hs).trans test) run', ht⟩
      | exact ⟨_, .branch_neg ((guard hs).trans test) run', ht⟩
  case loop_exit | loopUntil_exit =>
    intro _ _ _ h
    refine ⟨∅, ∅, by simp, Frame.refl _, ?_⟩
    intro D s' _ hs
    first
      | exact ⟨_, .loop_exit ((guard hs).trans h), hs⟩
      | exact ⟨_, .loopUntil_exit ((guard hs).trans h), hs⟩
  all_goals
    first
      | intro _ _ _ _ _ _ _ test _ _ left right
      | intro _ _ _ _ _ _ _ _ _ left right
    obtain ⟨R, W, le, frame, replay⟩ := left
    obtain ⟨S, V, le', frame', replay'⟩ := right
    refine ⟨R ∪ S, W ∪ V, ?_, ?_, ?_⟩
    · have := Finset.card_union_le R S
      have := Finset.card_union_le W V
      omega
    · simpa only [Finset.coe_union, Set.union_self] using frame.union frame'
    · intro D s' hd hs
      rw [Finset.coe_union, Set.disjoint_union_left] at hd
      obtain ⟨u', run₁, hu⟩ := replay D s' hd.1 hs
      obtain ⟨t', run₂, ht⟩ := replay' D u' hd.2 hu
      first
        | exact ⟨_, .seq run₁ run₂, ht⟩
        | exact ⟨_, .loop_iter ((guard hs).trans test) run₁ run₂, ht⟩
        | exact ⟨_, .loopUntil_iter ((guard hs).trans test) run₁ run₂, ht⟩

/-- The assembled program returns the same register value in exactly the same
time after changing any collection of unread cells. -/
theorem replay_program {p : Code M r} {n : ℕ} {R W : Finset M.Address}
    (h : Footprint k p s t n R W) (out : Fin r) (pc : ∀ i ≤ p.size, M.validPC k i = true)
    (valid : M.validMove k (t.regs out) = true)
    {s' : Data M r} (hd : Disjoint (↑R : Set M.Address) D) (hs : Frame ∅ D s s') :
    Executes k (p.program out) ⟨0, s'⟩ (t.regs out) (n + 1) := by
  obtain ⟨t', run, ht⟩ := h.2 D s' hd hs
  rw [← ht.regs_eq] at valid ⊢
  exact Exec.executes run out pc valid

end Footprint
end RAMLib
