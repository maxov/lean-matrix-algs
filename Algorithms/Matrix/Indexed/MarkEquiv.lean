import Algorithms.Matrix.Indexed.MarkLevel
import Algorithms.Foundations.Sequence.LastMatch

/-! A group test only observes equality of keys and the capacity of
each occupied group. Rows may be permuted and keys may be reassigned. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel RAMLib.Sequence
variable {m n : ℕ} {l : Level m} {r : Level n} {α : Type} [DecidableEq α]

def Level.EquivAt (l : Level m) (r : Level n) (e : Fin m ≃ Fin n) :=
  (∀ i j, l.index i = l.index j ↔ r.index (e i) = r.index (e j)) ∧
    ∀ i, l.cap (l.index i) = r.cap (r.index (e i))

theorem Level.EquivAt.apply {e : Fin m ≃ Fin n} (h : l.EquivAt r e)
    (weights flags : Vec n) (K : ℝ) :
    Level.apply (weights ∘ e) K (flags ∘ e) l = Level.apply weights K flags r ∘ e := by
  funext i
  have sum : scattered l.index (weights ∘ e) 0 (l.index i) =
      scattered r.index weights 0 (r.index (e i)) := by
    simp only [scattered,Pi.zero_apply,zero_add]
    exact Fintype.sum_equiv e _ _ (fun j => if_congr (h.1 i j) rfl rfl)
  simp only [Level.apply,mark,sum,h.2 i,Function.comp_apply]

theorem fold_equiv {ls : List (Level m)} {rs : List (Level n)} {e : Fin m ≃ Fin n}
    (h : List.Forall₂ (fun a b => a.EquivAt b e) ls rs) (weights flags : Vec n) (K : ℝ) :
    ls.foldl (Level.apply (weights ∘ e) K) (flags ∘ e) =
      rs.foldl (Level.apply weights K) flags ∘ e := by
  induction h generalizing flags with
  | nil => rfl
  | cons a _ ih =>
    rw [List.foldl_cons,List.foldl_cons,a.apply,ih]

def grouped (key : Fin m → α) (capacity : Vec m) : Level m :=
  ⟨m,lastMatch key,capacity,le_rfl⟩

theorem grouped_equiv (key : Fin m → α) (capacity : Vec m) (e : Fin m ≃ Fin n)
    (same : ∀ i j, key i = key j ↔ r.index (e i) = r.index (e j))
    (cap : ∀ i, capacity i = r.cap (r.index (e i))) :
    (grouped key capacity).EquivAt r e := by
  refine ⟨fun i j => (lastMatch_eq key i j).trans (same i j),fun i => ?_⟩
  exact (cap _).trans (congrArg r.cap ((same _ _).mp (lastMatch_key key i)))

end MatrixAlgorithms.Indexed.Mark
