import Applications.Cut.Nonuniform.Solver.Binary.Model
import Algorithms.Solvers.SDP.Binary.Maximize

/-! Uniform polynomial binary time for constructing and optimizing
the bounded Gram system and normalizing its rational solution. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Binary
  MatrixAlgorithms.Rational.Binary Turing.MultiTapeTM
open scoped RatTable

attribute [local irreducible] RatTable.enc encRat

variable {α : Type} {e : α ↪ List Bool} {n k i j : α → ℕ}
  {W Q : α → RatTable} {B ε : α → ℚ}

namespace Table

@[local fun_prop] private theorem dist_polyTime
    (hn : ComputableInPolyTime n e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => dist (n a) (k a) (i a) (j a)) e encRat := by
  polytime [dist,entry]

@[local fun_prop] private theorem total_polyTime
    (hW : ComputableInPolyTime W e RatTable.enc) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun a => total (W a) (k a)) e encRat := by
  polytime [total,sumQ]

@[local fun_prop] private theorem tri_polyTime
    (hn : ComputableInPolyTime n e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun a => tri (n a) (i a) (j a) (k a)) e (encList encData) := by
  polytime [tri,scalar,tab,encData]

@[local fun_prop] private theorem triples_polyTime :
    ComputableInPolyTime triples encUnary (encList encData) := by
  polytime [triples]

theorem model_polyTime (hW : ComputableInPolyTime W e RatTable.enc)
    (hB : ComputableInPolyTime B e encRat) :
    ComputableInPolyTime (fun a => model (W a) (B a)) e (encList encData) := by
  polytime [model,scalar,tab,entry,encData]

theorem linear_polyTime : ComputableInPolyTime linear RatTable.enc (encList encRat) := by
  polytime [linear]

theorem matrix_polyTime {v : α → List ℚ} (hn : ComputableInPolyTime n e encUnary)
    (hv : ComputableInPolyTime v e (encList encRat)) :
    ComputableInPolyTime (fun a => matrix (n a) (v a)) e RatTable.enc := by
  polytime [matrix]

theorem normalize_polyTime (hW : ComputableInPolyTime W e RatTable.enc)
    (hQ : ComputableInPolyTime Q e RatTable.enc) :
    ComputableInPolyTime (fun a => normalize (W a) (Q a)) e RatTable.enc := by
  polytime [normalize,mass,sumQ]

end Table

/-- Compute a normalized Gram matrix given the two ordered weight tables
and arbitrary binary rational parameters, charging the parameters as well.
There is no geometric or bit-length promise on the input. -/
theorem solve_polyTime {C D : ∀ a, Fin (n a) → Fin (n a) → ℚ}
    (hC : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hD : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc)
    (hB : ComputableInPolyTime B e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun a => (solve (C a) (D a) (B a) (ε a)).map Table.table)
      e (encSilentOption RatTable.enc) := by
  have hn : ComputableInPolyTime n e encUnary := by
    change ComputableInPolyTime (fun a => (Table.table (D a)).numRows) e encUnary
    polytime
  have hL : ComputableInPolyTime (fun a => blocks (system (D a) (B a))) e (encList encData) :=
    (Table.model_polyTime hD hB).of_enc_eq fun a => congrArg _ (Table.model_eq (D a) (B a)).symm
  have hc : ComputableInPolyTime (fun a => List.ofFn (objective (C a) (B a)).2)
      e (encList encRat) :=
    (Table.linear_polyTime.comp hC).of_enc_eq fun a => congrArg _ (Table.linear_eq (C a) (B a)).symm
  have hr : ComputableInPolyTime (fun a => Pattern.cap (n a) * B a) e encRat := by
    polytime [Pattern.cap]
  have hm := maximize_polyTime (d := fun a => n a * n a) (L := fun a => system (D a) (B a))
    (c := fun a => (objective (C a) (B a)).2) (by polytime) hL hc hr
    (ComputableInPolyTime.rat_div' (.const 1) (weight_polyTime hL)) hε
  have hw := hm.optionMapWithInput
    (f := fun a v => Table.normalize (Table.table (D a)) (Table.matrix (n a) v))
    (Table.normalize_polyTime (hD.comp (.fst _ _)) (Table.matrix_polyTime (hn.comp (.fst _ _))
      (.snd _ _)))
  refine hw.of_enc_eq fun a => ?_
  simp only [solve, Option.map_map, Function.comp_def, Table.matrix_eq (B a), Table.normalize_eq]

end SC.Solver
