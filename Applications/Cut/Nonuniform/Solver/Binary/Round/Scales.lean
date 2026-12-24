import Applications.Cut.Nonuniform.Solver.Binary.Round.Pick
import Applications.Cut.Nonuniform.Trial.Theory.Reindex
import Algorithms.Matrix.Rational.Binary

/-! Compute the greedy scales in the exact order used by `SC.unpack`.
Duplicate and zero distance entries need no preprocessing. -/
namespace SC.Solver.Round
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable
variable {n i : ℕ} {d : Fin n → Fin n → ℚ}

def candidates (D : RatTable) :=
  D.rows.flatten.map fun r => r / 4096

def scales (D : RatTable) := ordered (candidates D) (D.numRows * D.numRows)

private abbrev table (d : Fin n → Fin n → ℚ) := RowTable.ofMatrix (Matrix.of d)

theorem eligible_iff (d : Fin n → Fin n → ℚ) (lo q : ℚ) :
    q ∈ eligible (candidates (table d)) lo ↔ q ∈ Radii.options d lo (n*n) := by
  rw [Radii.mem_full]
  simp [eligible,candidates,table,RowTable.ofMatrix,List.mem_flatten,List.mem_ofFn]

private theorem first {lo : ℚ} (h : Radii.Cursor d i lo)
    (hi : i < (rationalScales d).card) :
    least (eligible (candidates (table d)) lo) = some (Radii.atRank d ⟨i,hi⟩) := by
  have eq := Radii.first h hi
  unfold Radii.best at eq
  split at eq
  next ne =>
    rw [← eq]
    exact least_eq ((eligible_iff ..).mpr (Finset.min'_mem _ ne))
      (fun q hq => Finset.min'_le _ q ((eligible_iff ..).mp hq))
  next => exact False.elim ((Radii.rank_pos ⟨i,hi⟩).ne eq)

private theorem last {lo : ℚ} (h : Radii.Cursor d (rationalScales d).card lo) :
    least (eligible (candidates (table d)) lo) = none := by
  apply List.find?_eq_none.mpr
  intro q hq _
  obtain ⟨u,le,_⟩ := Radii.lower h q ((eligible_iff ..).mp hq)
  exact u.isLt.not_ge le

theorem pick_some (hi : i < (rationalScales d).card) :
    pick (candidates (table d)) i = some (Radii.atRank d ⟨i,hi⟩) := by
  induction i with
  | zero =>
    change least (eligible _ (8*0)) = _
    exact first (.inl ⟨rfl,mul_zero _⟩) hi
  | succ i ih =>
    rw [pick, Function.iterate_succ_apply']
    rw [←pick, ih (by omega)]
    exact first (.inr ⟨⟨i,by omega⟩,rfl,rfl⟩) hi

theorem pick_none (hi : (rationalScales d).card ≤ i) :
    pick (candidates (table d)) i = none := by
  induction i,hi using Nat.le_induction with
  | base =>
    generalize hr : (rationalScales d).card = r
    cases r with
    | zero =>
      change least (eligible _ (8*0)) = _
      exact last (.inl ⟨hr,mul_zero _⟩)
    | succ k =>
      rw [pick, Function.iterate_succ_apply', ←pick, pick_some (by omega)]
      exact last (.inr ⟨⟨k,by omega⟩,hr,rfl⟩)
  | succ i _ ih =>
    rw [pick, Function.iterate_succ_apply', ←pick, ih]
    rfl

theorem scales_eq (d : Fin n → Fin n → ℚ) :
    scales (RowTable.ofMatrix (Matrix.of d)) = List.ofFn (Radii.atRank d) := by
  let r := (rationalScales d).card
  have le : r ≤ n*n := by simpa [r] using rationalScales_card d
  let atPos (i : ℕ) := (pick (candidates (table d)) i).elim 0 id
  have head : (List.range r).map atPos = List.ofFn (Radii.atRank d) := by
    rw [List.map_range_eq_ofFn]
    apply congrArg List.ofFn
    funext i
    unfold atPos
    rw [pick_some i.isLt]
    rfl
  have tail : (((List.range (n*n-r)).map (fun b => r+b)).map atPos).filter
      (fun q => decide (0 < q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    simp [atPos, pick_none (d := d) (Nat.le_add_right r b)]
  have pos : (List.ofFn (Radii.atRank d)).filter (fun q => decide (0 < q)) =
      List.ofFn (Radii.atRank d) := by
    apply List.filter_eq_self.mpr
    intro q h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact decide_eq_true (Radii.rank_pos i)
  change ((List.range (n*n)).map atPos).filter _ = _
  have split : List.range (n*n) =
      List.range r ++ (List.range (n*n-r)).map (fun b => r+b) := by
    rw [←List.range_add,Nat.add_sub_of_le le]
  rw [split,List.map_append,List.filter_append,head,pos,tail,List.append_nil]

attribute [local irreducible] RatTable.enc encRat

@[fun_prop] theorem scales_polyTime : ComputableInPolyTime scales RatTable.enc (encList encRat) := by
  polytime [scales,candidates]

end SC.Solver.Round
