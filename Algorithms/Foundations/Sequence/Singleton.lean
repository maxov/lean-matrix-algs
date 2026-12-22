module
public import Algorithms.Foundations.Sequence.Shelf

/-! Recognize a one-entry path and replace its weight without disturbing unrelated records. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

theorem Rope.of_singleton {r : Rope α} {v : α × ℝ} (eq : r.items = [v]) :
    r = Rope.pack (Tree.leaf v) := by
  cases r with
  | empty => cases eq
  | full c =>
    obtain ⟨h,t⟩ := c
    have ht := Rope.height_lt t (w := 1) (by change t.items = _ at eq; rw [eq]; exact (by decide : 1 < 2^1))
    obtain rfl := Nat.eq_zero_of_le_zero (by omega : h ≤ 0)
    obtain ⟨t,ok⟩ := t
    cases t with
    | leaf x =>
      change [x] = [v] at eq
      obtain rfl := List.cons.inj eq |>.1
      rfl

variable [DecidableEq α]

def Shelf.replace (a : Shelf α) (v : α) (k : ℝ) :=
  let r := Rope.pack (Tree.leaf (v,k))
  (a.applyLog r.mark).save r

theorem Shelf.replace_spec (a : Shelf α) (v : α) (k : ℝ) :
    (a.replace v k).Holds (Rope.pack (Tree.leaf (v,k))) ∧
    a.Keeps (a.replace v k) [v] := by
  let r := Rope.pack (Tree.leaf (v,k))
  have plan := (Rope.Ready.keep (g := a.guide) (r := r) trivial).close
  have key : r.keys = [v] := rfl
  have nd : r.keys.Nodup := by simp [key]
  refine ⟨Shelf.saved (s := a.applyLog r.mark) (plan.done nd),?_⟩
  intro l hl sep
  exact (hl.applyLog (u := r.mark) plan.withinKeys sep).save (l := r) sep

end RAMLib.Sequence
