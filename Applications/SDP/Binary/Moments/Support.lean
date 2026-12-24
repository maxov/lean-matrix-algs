import Applications.SDP.Theory.Moments.Support
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Encode monomials as bit masks. Symmetric difference is bitwise XOR.
The order of the moment variables is computed from the input rows. -/
namespace MatrixAlgorithms.SDP.Moments.Binary
open Turing.MultiTapeTM
open scoped symmDiff
variable {n : ℕ}

abbrev Masks := List (List Bool)
abbrev encMasks := encList encBits

def mask (a : Finset (Fin n)) := List.ofFn fun i => decide (i ∈ a)

theorem mask_injective : Function.Injective (@mask n) := by
  intro a b h
  ext i
  simpa using congrFun (List.ofFn_injective h) i

def masks (s : Supports n) : Masks := s.map mask

@[simp] theorem length_masks (s : Supports n) : (masks s).length = s.length := List.length_map _

@[simp] theorem masks_dedup (s : Supports n) :
    (masks s).dedup = masks s.dedup := List.dedup_map_of_injective mask_injective _

def combine (u v : List Bool) := u.zipWith Bool.xor v

@[simp] theorem combine_mask (a b : Finset (Fin n)) :
    combine (mask a) (mask b) = mask (a ∆ b) := by
  refine List.ext_getElem (by simp [combine, mask]) ?_
  intro i h k
  simp only [combine, mask, List.getElem_zipWith, List.getElem_ofFn, Finset.mem_symmDiff]
  let j : Fin n := ⟨i, by simpa [mask] using k⟩
  change (decide (j ∈ a) ^^ decide (j ∈ b)) = decide (j ∈ a ∧ j ∉ b ∨ j ∈ b ∧ j ∉ a)
  by_cases ha : j ∈ a <;> by_cases hb : j ∈ b <;> simp [ha, hb]

def nonzero (u : List Bool) : Bool := u.any id

@[simp] theorem nonzero_mask (a : Finset (Fin n)) : nonzero (mask a) = decide (a ≠ ∅) := by
  rw [Bool.eq_iff_iff]
  simp [nonzero, mask, List.mem_ofFn, Finset.Nonempty]

def pairs (s : Masks) :=
  ((s.flatMap fun a => s.map fun b => combine a b).filter nonzero).dedup

@[simp] theorem pairs_masks (s : Supports n) : pairs (masks s) = masks (products s) := by
  have eq : (masks s).flatMap (fun a => (masks s).map fun b => combine a b) =
      masks (s.flatMap fun a => s.map fun b => a ∆ b) := by
    simp [masks, List.flatMap_map, List.map_flatMap, Function.comp_def]
  rw [pairs, eq]
  simp only [masks, List.filter_map, Function.comp_def, nonzero_mask,
    List.dedup_map_of_injective mask_injective, products]

section Complexity
attribute [local irreducible] encBits
variable {α : Type} {e : α ↪ List Bool} {u v : α → List Bool} {s : α → Masks}

@[fun_prop] theorem combine_polyTime (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => combine (u x) (v x)) e encBits :=
  (ComputableInPolyTime.bitsZipWith _).comp (hu.prod hv)

@[fun_prop] theorem nonzero_polyTime (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x => nonzero (u x)) e encBool := by
  polytime [nonzero]

@[fun_prop] theorem pairs_polyTime (hs : ComputableInPolyTime s e encMasks) :
    ComputableInPolyTime (fun x => pairs (s x)) e encMasks := by
  unfold encMasks at *
  polytime [pairs]

end Complexity
end MatrixAlgorithms.SDP.Moments.Binary
