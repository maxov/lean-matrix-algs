import Algorithms.Matrix.Rational.Binary
import Applications.Cut.Nonuniform.Reduction.Theory.RationalSweep

/-! Exact ordered-pair cut weight from a rational indicator vector.
All entries are read, including parallel orientations and the diagonal. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

namespace Select

def cost (W : RatTable) (S : List ℚ) : ℚ :=
  ((List.range W.numRows).map fun i =>
    ((List.range W.numCols).map fun j =>
      if S.getD i 0 = S.getD j 0 then 0 else W.entry i j).sum).sum

theorem cost_eq {n : ℕ} (W : Fin n → Fin n → ℚ) (S : Finset (Fin n)) :
    cost (RowTable.ofMatrix (Matrix.of W))
      (List.ofFn fun i => if i ∈ S then (1:ℚ) else 0) = rationalCutCost W S := by
  simp [cost,rationalCutCost,List.map_range_eq_ofFn,List.sum_ofFn,List.getD_eq_getElem?_getD]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ∈ S <;> by_cases g : j ∈ S <;> simp [h,g]

attribute [local irreducible] RatTable.enc encRat
@[fun_prop] theorem cost_polyTime {α : Type} {e : α ↪ List Bool}
    {W : α → RatTable} {S : α → List ℚ}
    (hW : ComputableInPolyTime W e RatTable.enc)
    (hS : ComputableInPolyTime S e (encList encRat)) :
    ComputableInPolyTime (fun a => cost (W a) (S a)) e encRat := by
  polytime [cost]

end Select

theorem rationalCutCost_polyTime {α : Type} {e : α ↪ List Bool} {n : α → ℕ}
    {W : ∀ a, Fin (n a) → Fin (n a) → ℚ} {S : ∀ a, Finset (Fin (n a))}
    (hW : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (W a))) e RatTable.enc)
    (hS : ComputableInPolyTime (fun a => List.ofFn fun i => if i ∈ S a then (1:ℚ) else 0)
      e (encList encRat)) :
    ComputableInPolyTime (fun a => rationalCutCost (W a) (S a)) e encRat :=
  (Select.cost_polyTime hW hS).of_enc_eq fun a => congrArg _ (Select.cost_eq (W a) (S a)).symm

end SC.Solver
