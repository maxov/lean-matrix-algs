import Applications.Cut.Nonuniform.Solver.Binary.Select.Sweep
import Applications.Cut.Nonuniform.Rounding.Theory.Repeat

/-!
# Selecting the best trial

Fold from the right to resolve ties in favor of the earliest successful
trial. Each step keeps the existing indicator or copies one input vector,
so all intermediate bit lengths are bounded even on malformed lists.
-/
namespace SC.Solver.Select
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

def choose (p : RatTable × RatTable) (acc v : List ℚ) : List ℚ :=
  if 0 < cost p.2 v ∧
    (cost p.2 acc ≤ 0 ∨ cost p.1 v * cost p.2 acc ≤ cost p.1 acc * cost p.2 v) then v else acc

def pick (C D : RatTable) (L : List (List ℚ)) : List ℚ :=
  L.reverse.foldl (choose (C,D)) (List.replicate C.numRows 0)

theorem pick_eq {n : ℕ} (C D : Fin n → Fin n → ℚ) (L : List (Finset (Fin n))) :
    pick (RowTable.ofMatrix (Matrix.of C)) (RowTable.ofMatrix (Matrix.of D))
      (L.map fun S => List.ofFn fun i => if i ∈ S then (1:ℚ) else 0) =
      List.ofFn fun i => if i ∈ best C D L then (1:ℚ) else 0 := by
  induction L with
  | nil => simp [pick,best,List.ofFn_const]
  | cons S L ih =>
    unfold pick at ih ⊢
    rw [List.map_cons,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    simp only [choose,best,better,cost_eq]
    split <;> rfl

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {C D : α → RatTable} {L : α → List (List ℚ)}

@[fun_prop] theorem pick_polyTime (hc : ComputableInPolyTime C e RatTable.enc)
    (hd : ComputableInPolyTime D e RatTable.enc)
    (hL : ComputableInPolyTime L e (encList (encList encRat))) :
    ComputableInPolyTime (fun a => pick (C a) (D a) (L a)) e (encList encRat) := by
  have hrev : ComputableInPolyTime (fun a => (L a).reverse) e (encList (encList encRat)) := by
    polytime
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encList encRat) (encB := encList encRat)
    (par := fun a => (C a,D a)) (init := fun a => List.replicate (C a).numRows 0)
    (step := choose) (hc.prod hd) hrev (by polytime) (by polytime [choose])
    hrev.polyBounded_length ?_
  intro a acc v hv
  have hsize := length_le_encList_of_mem (encList encRat) hv
  unfold choose
  split <;> omega

end SC.Solver.Select
