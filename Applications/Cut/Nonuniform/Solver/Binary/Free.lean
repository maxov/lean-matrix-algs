import Applications.Cut.Nonuniform.Solver.Binary.Component
import Applications.Cut.Nonuniform.Solver.Binary.Select.Cost

/-! A binary prepass for zero-capacity cuts. The search returns the
component of the least qualifying vertex, in the original vertex order. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

namespace Free

def qualifies (C D : RatTable) (x : ℕ) :=
  let S := component C x
  decide (0 < Select.cost D S ∧ Select.cost C S = 0)

def search (C D : RatTable) :=
  ((List.range C.numRows).find? (qualifies C D)).map (component C)

variable {n : ℕ} (C D : Fin n → Fin n → ℚ)
local notation "A" => RowTable.ofMatrix (Matrix.of C)
local notation "B" => RowTable.ofMatrix (Matrix.of D)

theorem qualifies_iff (i : Fin n) : qualifies A B i.val = true ↔ i ∈ freeSeeds C D := by
  simp [qualifies,component_eq,Select.cost_eq,freeSeeds]

theorem search_eq : search A B =
    (freeCut C D).map fun S => List.ofFn fun i => if i ∈ S then (1:ℚ) else 0 := by
  rw [search,RowTable.numRows_ofMatrix,freeCut]
  by_cases h : (freeSeeds C D).Nonempty
  · let p := (freeSeeds C D).min' h
    have first : (List.range n).find? (qualifies A B) = some p.val := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨(qualifies_iff C D p).mpr (Finset.min'_mem _ _),p.val,
        by simp,by simp,?_⟩
      intro j hj
      rw [List.getElem_range,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hit =>
        (Nat.not_le_of_lt hj) (Finset.min'_le (freeSeeds C D) ⟨j,hj.trans p.isLt⟩
          ((qualifies_iff C D ⟨j,hj.trans p.isLt⟩).mp hit))
    simp only [first,Option.map_some,dite_eq_left h,component_eq,p]
  · have none : (List.range n).find? (qualifies A B) = none := by
      refine List.find?_eq_none.mpr fun i hi hit =>
        h ⟨⟨i,List.mem_range.mp hi⟩,(qualifies_iff C D ⟨i,List.mem_range.mp hi⟩).mp hit⟩
    simp [none,h]

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {U V : α → RatTable}

theorem search_polyTime (hU : ComputableInPolyTime U e RatTable.enc)
    (hV : ComputableInPolyTime V e RatTable.enc) :
    ComputableInPolyTime (fun a => search (U a) (V a)) e (encSilentOption (encList encRat)) := by
  polytime [search,qualifies]

end Free

theorem freeCut_polyTime {α : Type} {e : α ↪ List Bool} {n : α → ℕ}
    {C D : ∀ a, Fin (n a) → Fin (n a) → ℚ}
    (hC : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (C a))) e RatTable.enc)
    (hD : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (D a))) e RatTable.enc) :
    ComputableInPolyTime (fun a => (freeCut (C a) (D a)).map fun S =>
      List.ofFn fun i => if i ∈ S then (1:ℚ) else 0) e (encSilentOption (encList encRat)) :=
  (Free.search_polyTime hC hD).of_enc_eq fun a => congrArg _ (Free.search_eq (C a) (D a)).symm

end SC.Solver
