import Applications.Cut.Nonuniform.Solver.Binary.Select.Best

/-!
# Uniform binary selection for repeated NonuniformCut trials

Consume a matrix of exact rational scores, one row per trial. The output
is the original algorithm's cut as a dense vector of zeroes and ones,
including ties, failed sweeps and an empty batch.
-/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

namespace Select

def run (C D scores : RatTable) : List ℚ :=
  pick C D (scores.rows.map (sweep C D))

theorem run_eq {m n : ℕ} (C D : Fin n → Fin n → ℚ) (scores : Fin m → Fin n → ℚ) :
    run (RowTable.ofMatrix (Matrix.of C)) (RowTable.ofMatrix (Matrix.of D))
      (RowTable.ofMatrix (Matrix.of scores)) =
    List.ofFn fun i =>
      if i ∈ best C D ((List.finRange m).map (fun j => rationalSweep C D (scores j)))
      then (1:ℚ) else 0 := by
  rw [← pick_eq,run]
  have rows : (RowTable.ofMatrix (Matrix.of scores)).rows =
      (List.finRange m).map fun i => List.ofFn (scores i) := List.ofFn_eq_map
  simp only [rows,List.map_map,Function.comp_def,sweep_eq]

attribute [local irreducible] RatTable.enc encRat
@[fun_prop] theorem run_polyTime {α : Type} {e : α ↪ List Bool} {C D scores : α → RatTable}
    (hC : ComputableInPolyTime C e RatTable.enc) (hD : ComputableInPolyTime D e RatTable.enc)
    (hscores : ComputableInPolyTime scores e RatTable.enc) :
    ComputableInPolyTime (fun a => run (C a) (D a) (scores a)) e (encList encRat) := by
  polytime [run]

end Select

theorem select_polyTime {α : Type} {e : α ↪ List Bool} {n m : α → ℕ}
    {C D : ∀ a, Fin (n a) → Fin (n a) → ℚ} {scores : ∀ a, Fin (m a) → Fin (n a) → ℚ}
    (hC : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (C a))) e RatTable.enc)
    (hD : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (D a))) e RatTable.enc)
    (hscores : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (scores a)))
      e RatTable.enc) :
    ComputableInPolyTime (fun a => List.ofFn fun i =>
      if i ∈ best (C a) (D a) ((List.finRange (m a)).map
        (fun j => rationalSweep (C a) (D a) (scores a j))) then (1:ℚ) else 0)
      e (encList encRat) :=
  (Select.run_polyTime hC hD hscores).of_enc_eq fun a =>
    congrArg _ (Select.run_eq (C a) (D a) (scores a)).symm

end SC.Solver
