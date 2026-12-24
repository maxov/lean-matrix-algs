import Applications.SDP.Binary.Moments.Support
import Applications.SDP.Theory.Moments.Solve
import Algorithms.Solvers.SDP.Binary.Forms

/-! Construct the dense coefficient tables from support masks. All
occurrences of the same nonconstant product refer to the same column. -/
namespace MatrixAlgorithms.SDP.Moments.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.SDP.Binary
open scoped RatTable
variable {n : ℕ}

def coefficient (rows cols : Masks) (k i j : ℕ) : ℚ :=
  let a := combine (rows.getD i []) (rows.getD j [])
  if k = 0 then (if nonzero a then 0 else 1)
  else if cols.getD (k-1) [] = a then 1 else 0

def compile (rows : Masks) : List Data :=
  let cols := pairs rows
  [tab cols.length rows.dedup.length (coefficient rows.dedup cols)]

theorem get_mask (s : Supports n) (i : Fin s.length) :
    (masks s).getD i.val [] = mask (s.get i) := by
  simp [masks, List.getD_eq_getElem?_getD]

theorem coefficient_eq (s : Supports n) (k : Fin ((products s).length+1)) (i j : Index s) :
    coefficient (masks s.dedup) (masks (products s)) k.val i.val j.val =
      slot (entry s i j) k := by
  cases k using Fin.cases with
  | zero =>
    simp only [coefficient, Fin.val_zero, get_mask, combine_mask, nonzero_mask, slot, entry,
      linear, pair, Fin.cons_zero, ite_true, decide_eq_true_eq]
    simp
  | succ k =>
    simp only [coefficient, Fin.val_succ, Nat.succ_ne_zero, ite_false, get_mask, combine_mask,
      Nat.add_sub_cancel, slot, entry, linear, pair, Fin.cons_succ, mask_injective.eq_iff]

theorem compile_eq (s : Supports n) : compile (masks s) = blocks (system s) := by
  simp only [compile, pairs_masks, masks_dedup, length_masks, system, blocks, List.map_cons,
    List.map_nil]
  exact congrArg (fun a => [a]) (tab_eq _ _ _ (coefficient_eq s))

section Complexity
attribute [local irreducible] encBits encRat RatTable.enc
variable {α : Type} {e : α ↪ List Bool} {u v : α → Masks} {k i j : α → ℕ}

@[fun_prop] theorem coefficient_polyTime (hu : ComputableInPolyTime u e encMasks)
    (hv : ComputableInPolyTime v e encMasks)
    (hk : ComputableInPolyTime k e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => coefficient (u x) (v x) (k x) (i x) (j x)) e encRat := by
  unfold encMasks at *
  polytime [coefficient]

@[fun_prop] theorem compile_polyTime :
    ComputableInPolyTime compile encMasks (encList encData) := by
  unfold encMasks
  polytime [compile, tab]

end Complexity
end MatrixAlgorithms.SDP.Moments.Binary
