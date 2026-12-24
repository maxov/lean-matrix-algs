import Algorithms.Solvers.SDP.Binary.Check
import Algorithms.Solvers.SDP.Theory.CheckSlack

/-! Cost of checking a residual, including the full shifted PSD test. -/
namespace MatrixAlgorithms.SDP.Binary.Check
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

def shift (A : RatTable) (t : ℚ) : RatTable :=
  RowTable.tabulate A.numRows A.numCols fun i j => A.entry i j + if i = j then t else 0

def slack (P : Data) (c : List ℚ) (R ε δ : ℚ) (x : List ℚ) (t : ℚ) (Y : RatTable) :=
  decide (0 ≤ t) && decide (t ≤ δ) && psd (shift (eval P x) t) &&
    psd Y && decide (dot c x ≤ lower P c R Y + ε)

theorem shift_eq {n : ℕ} (A : Block n ℚ) (t : ℚ) :
    shift (RowTable.ofMatrix A) t = RowTable.ofMatrix (A + t • 1) := by
  apply tabulate_ofMatrix
  intro i j
  by_cases h : i = j <;> simp [Fin.val_inj,h]

theorem slack_eq {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R ε δ : ℚ)
    (x : Fin d → ℚ) (t : ℚ) (Y : Block n ℚ) :
    slack (pack P) (List.ofFn c) R ε δ (List.ofFn x) t (RowTable.ofMatrix Y) =
      P.checkSlack c R ε δ x t Y := by
  simp [slack,Pencil.checkSlack,eval_eq,shift_eq]

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool}
    {P : α → Data} {A Y : α → RatTable} {c x : α → List ℚ} {R ε δ t : α → ℚ}

@[fun_prop] theorem shift_polyTime (ha : ComputableInPolyTime A e RatTable.enc)
    (ht : ComputableInPolyTime t e encRat) :
    ComputableInPolyTime (fun a => shift (A a) (t a)) e RatTable.enc := by
  polytime [shift]

@[fun_prop] theorem slack_polyTime (hp : ComputableInPolyTime P e encData)
    (hc : ComputableInPolyTime c e (encList encRat)) (hr : ComputableInPolyTime R e encRat)
    (he : ComputableInPolyTime ε e encRat) (hd : ComputableInPolyTime δ e encRat)
    (hx : ComputableInPolyTime x e (encList encRat)) (ht : ComputableInPolyTime t e encRat)
    (hy : ComputableInPolyTime Y e RatTable.enc) :
    ComputableInPolyTime (fun a => slack (P a) (c a) (R a) (ε a) (δ a) (x a) (t a) (Y a))
      e encBool := by
  polytime [slack]

end MatrixAlgorithms.SDP.Binary.Check
