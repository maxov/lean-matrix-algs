import Algorithms.Matrix.Separation.Binary.Size

/-!
# Uniform polynomial bit complexity of exact PSD separation

The same multitape machine handles all row dimensions, coefficient sizes
and singularity patterns. Matrix dimensions are unary and the entries are
signed binary rationals. The output is empty on acceptance and otherwise
contains a rational vector witnessing a strictly negative quadratic form.
-/
namespace MatrixAlgorithms.PSD
namespace Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix RatTable
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}

attribute [local irreducible] RatTable.enc encRat

theorem run_polyTime : ComputableInPolyTime run RatTable.enc cursorEnc := by
  exact (ComputableInPolyTime.foldlWith_spec
    (encIn := RatTable.enc) (encP := encUnary) (encA := encUnary) (encB := cursorEnc)
    (par := fun T : RatTable => T.numRows) (list := fun T => List.range T.numRows)
    (init := fun T => (initial T,0)) (step := advance)
    (by polytime) (by polytime) (by polytime [cursorEnc]) advance_polyTime
    Valid start (fun _ _ _ a pre h => h.next a pre) limit_poly
    (fun _ _ _ pre h => h.size pre)).1

/-- A single exact separator with no promises on the encoded input size. -/
theorem search_polyTime :
    ComputableInPolyTime search RatTable.enc (encSilentOption (encList encRat)) :=
  finish_polyTime (n := fun T : RatTable => T.numRows) (by polytime) run_polyTime

@[fun_prop] theorem search_comp {α : Type} {enc : α ↪ List Bool} {T : α → RatTable}
    (h : ComputableInPolyTime T enc RatTable.enc) :
    ComputableInPolyTime (fun a => search (T a)) enc (encSilentOption (encList encRat)) :=
  search_polyTime.comp h

theorem search_eq_none (sym : Aᵀ = A) :
    search (RowTable.ofMatrix A) = none ↔ (A.map (fun q => (q : ℝ))).PosSemidef := by
  rw [search_ofMatrix A sym,Option.map_eq_none_iff,separate_eq_none sym]

theorem search_witness (sym : Aᵀ = A) {v : List ℚ}
    (h : search (RowTable.ofMatrix A) = some v) :
    ∃ x : Fin n → ℚ, v = List.ofFn x ∧ x ⬝ᵥ A.mulVec x < 0 := by
  rw [search_ofMatrix A sym,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,rfl,separate_negative sym hx⟩

end Binary

end MatrixAlgorithms.PSD
