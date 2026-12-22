import Algorithms.Foundations.Sequence.Minimum
import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.List.OfFn

/-! Stable minimum of an indexed vector. Transport the winning payload
to any enumeration without requiring distinct scores or payloads. -/
namespace MatrixAlgorithms.Order
open RAMLib.Sequence
noncomputable section
variable {n : ℕ} {α β : Type}

def entries (x : Vec n) := List.ofFn (fun i => (i,x i))

def firstMin (x : Vec n) (pos : 0 < n) : Fin n :=
  ((entries x).foldl lower (⟨0,pos⟩,x ⟨0,pos⟩)).1

def spike (j i : Fin n) : ℝ := if i = j then 1 else 0

theorem lower_map (f : α → β) (xs : List (α × ℝ)) (z : α × ℝ) :
    Prod.map f id (xs.foldl lower z) =
      (xs.map (Prod.map f id)).foldl lower (Prod.map f id z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons]
    simp only [lower,Prod.map_snd,id_eq,apply_ite]

theorem firstMin_map (pos : 0 < n) (f : Fin n → α) (key : α → ℝ) :
    f (firstMin (key ∘ f) pos) =
      (((List.ofFn f).map (fun i => (i,key i))).foldl lower
        (f ⟨0,pos⟩,key (f ⟨0,pos⟩))).1 := by
  have eq := congrArg Prod.fst (lower_map f (entries (key ∘ f))
    (⟨0,pos⟩,key (f ⟨0,pos⟩)))
  simp only [entries,List.map_ofFn] at eq
  rw [List.map_ofFn]
  exact eq

theorem firstMin_le (x : Vec n) (pos : 0 < n) (i : Fin n) : x (firstMin x pos) ≤ x i := by
  suffices ∀ (l : List (Fin n)) (j : Fin n),
      let z := (l.map (fun k => (k,x k))).foldl lower (j,x j)
      x z.1 ≤ x j ∧ ∀ k ∈ l, x z.1 ≤ x k by
    have h := this (List.ofFn id) ⟨0,pos⟩
    simp only [List.map_ofFn] at h
    exact h.2 i (by simp [List.mem_ofFn])
  intro l
  induction l with
  | nil => simp
  | cons k l ih =>
    intro j
    rw [List.map_cons,List.foldl_cons,lower]
    dsimp only
    split
    next le =>
      obtain ⟨a,b⟩ := ih j
      exact ⟨a,fun _ m => (List.mem_cons.mp m).elim (fun eq => eq ▸ a.trans le) (b _)⟩
    next gt =>
      obtain ⟨a,b⟩ := ih k
      exact ⟨a.trans (le_of_not_ge gt),fun _ m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ a) (b _)⟩

end
end MatrixAlgorithms.Order
