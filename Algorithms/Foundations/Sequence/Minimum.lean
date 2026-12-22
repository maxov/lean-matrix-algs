module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic

/-! Cached minima with payloads. Adding the same amount to every
weight leaves the winning payload unchanged. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

def offset (d : ℝ) (x : α × ℝ) := (x.1,x.2+d)

def lower (x y : α × ℝ) := if x.2 ≤ y.2 then x else y

structure Minimum (x : α × ℝ) (xs : List (α × ℝ)) : Prop where
  mem : x ∈ xs
  le : ∀ y ∈ xs, x.2 ≤ y.2

variable {x y : α × ℝ} {xs ys : List (α × ℝ)}

theorem Minimum.single (x : α × ℝ) : Minimum x [x] :=
  ⟨by simp,by simp⟩

theorem Minimum.append (a : Minimum x xs) (b : Minimum y ys) :
    Minimum (lower x y) (xs ++ ys) := by
  unfold lower
  split
  next le =>
    refine ⟨List.mem_append_left _ a.mem,fun z m => ?_⟩
    exact (List.mem_append.mp m).elim (a.le z) (fun h => le.trans (b.le z h))
  next gt =>
    refine ⟨List.mem_append_right _ b.mem,fun z m => ?_⟩
    exact (List.mem_append.mp m).elim (fun h => (le_of_not_ge gt).trans (a.le z h)) (b.le z)

theorem Minimum.shift (a : Minimum x xs) (d : ℝ) :
    Minimum (offset d x) (xs.map (offset d)) := by
  refine ⟨List.mem_map_of_mem a.mem,?_⟩
  intro z m
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  exact add_le_add_left (a.le y h) _

@[simp] theorem offset_zero : offset (α := α) 0 = id := by ext <;> simp [offset]

@[simp] theorem offset_comp (a d : ℝ) :
    offset (α := α) d ∘ offset a = offset (a+d) := by
  ext <;> simp [offset,add_assoc]

end RAMLib.Sequence
