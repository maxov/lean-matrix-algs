import Algorithms.Matrix.Indexed.MarkProgram

/-! Interpret group tests with an arbitrary finite source set and compact keys.
A single set of source weights is shared across all tests. -/
namespace MatrixAlgorithms.Indexed.Mark
open Finset Kernel
noncomputable section
variable {I J L : Type} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (key : L → I → J) (cap : L → J → ℝ) (wt : I → ℝ) (K : ℝ)

def level (l : L) : Level A.card where
  n := (A.image (key l)).card
  index := (compact A (key l) 0).index
  cap := COO.pack (A.image (key l)) (cap l)
  bound := card_image_le

def exceeds (l : L) (v : I) : Prop :=
  K*cap l (key l v) < ∑ u ∈ A with key l u = key l v, wt u

open Classical in
theorem apply_at (l : L) (flags : Vec A.card) (i : Fin A.card) :
    Level.apply (COO.pack A wt) K flags (level A key cap l) i =
      if exceeds A key cap wt K l (A.equivFin.symm i) then 1 else flags i := by
  have eq := List.ofFn_injective (compact_result A (key l) wt)
  change scattered (level A key cap l).index (COO.pack A wt) 0 =
    COO.pack (A.image (key l)) (COO.scatter A.toList (key l) wt).1 at eq
  rw [Level.apply,eq,mark]
  simp [level,compact,COO.pack,COO.scatter_finset,exceeds]

open Classical in
theorem fold_at (ls : List L) (flags : Vec A.card) (i : Fin A.card) :
    ((ls.map (level A key cap)).foldl (Level.apply (COO.pack A wt) K) flags) i =
      if ∃ l ∈ ls, exceeds A key cap wt K l (A.equivFin.symm i) then 1 else flags i := by
  induction ls generalizing flags with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons,List.foldl_cons,ih,apply_at]
    simp only [List.mem_cons]
    split_ifs <;> first | rfl | grind

end
end MatrixAlgorithms.Indexed.Mark
