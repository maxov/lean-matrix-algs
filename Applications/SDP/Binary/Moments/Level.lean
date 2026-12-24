import Applications.SDP.Binary.Moments.Support

/-! Generating the full basis in polynomial time for each fixed level.
The exponent can depend on the level. A variable level is handled by
supplying the actual row list, whose length contributes to the input. -/
namespace MatrixAlgorithms.SDP.Moments.Binary
open Turing.MultiTapeTM
variable {n : ℕ}

def extend (u : List Bool) (i : ℕ) :=
  (List.range u.length).map fun j => decide (j = i) || u.getD j false

def grow (s : Masks) :=
  (s ++ s.flatMap fun a => (List.range a.length).map (extend a)).dedup

theorem extend_mask (a : Finset (Fin n)) (i : Fin n) :
    extend (mask a) i.val = mask (insert i a) := by
  simp only [extend, mask, List.length_ofFn, List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext j
  simp [Finset.mem_insert, List.getD_eq_getElem?_getD, Fin.val_inj]

theorem grow_masks (k : ℕ) :
    grow (masks (level n k)) = masks (level n (k+1)) := by
  have eq (a : Finset (Fin n)) :
      (List.range (mask a).length).map (extend (mask a)) = masks (List.ofFn fun i => insert i a) := by
    rw [show (mask a).length = n from List.length_ofFn, List.map_range_eq_ofFn]
    simp [masks, List.map_ofFn, Function.comp_def, extend_mask]
  rw [grow, level, ← masks_dedup]
  simp only [masks, List.flatMap_map, eq, List.map_append, List.map_flatMap]

section Complexity
attribute [local irreducible] encBits

@[fun_prop] theorem extend_polyTime {α : Type} {e : α ↪ List Bool} {u : α → List Bool} {i : α → ℕ}
    (hu : ComputableInPolyTime u e encBits) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => extend (u x) (i x)) e encBits := by
  polytime [extend]

@[fun_prop] theorem grow_polyTime : ComputableInPolyTime grow encMasks encMasks := by
  unfold encMasks
  polytime [grow]

theorem level_polyTime (k : ℕ) :
    ComputableInPolyTime (fun n => masks (level n k)) encUnary encMasks := by
  induction k with
  | zero =>
    have h : ComputableInPolyTime (fun n => [(List.range n).map fun _ => false])
        encUnary (encList encBits) := by polytime
    refine h.of_enc_eq fun n => ?_
    simp [level, masks, mask]
  | succ k ih =>
    exact (grow_polyTime.comp ih).of_enc_eq fun _ => congrArg encMasks (grow_masks k).symm

end Complexity
end MatrixAlgorithms.SDP.Moments.Binary
