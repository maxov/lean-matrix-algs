import Algorithms.Matrix.Rational.Binary
import Algorithms.Matrix.Separation.Binary.Algorithm

/-! Polynomial time for each elementary operation on a binary table.
These lemmas accept arbitrary input contexts and malformed rows. -/
namespace MatrixAlgorithms.PSD
namespace Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {enc : α ↪ List Bool} {T : α → RatTable} {n k j : α → ℕ}

@[fun_prop] theorem initial_polyTime (h : ComputableInPolyTime T enc RatTable.enc) :
    ComputableInPolyTime (fun a => initial (T a)) enc RatTable.enc := by
  polytime [initial]

@[fun_prop] theorem update_polyTime (h : ComputableInPolyTime T enc RatTable.enc)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => update (T a) (k a)) enc RatTable.enc := by
  polytime [update]

@[fun_prop] theorem violation_polyTime (hn : ComputableInPolyTime n enc encUnary)
    (h : ComputableInPolyTime T enc RatTable.enc) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => violation (n a) (T a) (k a))
      enc (encSilentOption encUnary) := by
  polytime [violation]

@[fun_prop] theorem output_polyTime (hn : ComputableInPolyTime n enc encUnary)
    (h : ComputableInPolyTime T enc RatTable.enc) (hk : ComputableInPolyTime k enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => output (n a) (T a) (k a) (j a)) enc (encList encRat) := by
  polytime [output]

abbrev cursorEnc := encProd RatTable.enc encUnary

theorem advance_polyTime :
    ComputableInPolyTime (fun p : (ℕ × Cursor) × ℕ => advance p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary cursorEnc) encUnary) cursorEnc := by
  polytime [advance,cursorEnc]

@[fun_prop] theorem finish_polyTime {s : α → Cursor} (hn : ComputableInPolyTime n enc encUnary)
    (hs : ComputableInPolyTime s enc cursorEnc) :
    ComputableInPolyTime (fun a => finish (n a) (s a))
      enc (encSilentOption (encList encRat)) := by
  unfold cursorEnc at hs
  polytime [finish]

end Binary

end MatrixAlgorithms.PSD
