import Applications.Cut.Nonuniform.Solver.Theory.Point
import Applications.Cut.Nonuniform.Solver.Binary.Work

/-! Compute the geometric parameters and normalized solution from the
binary weight tables. The input contains no bound on a feasible point. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable
attribute [local irreducible] RatTable.enc encRat

variable {α : Type} {e : α ↪ List Bool} {n : α → ℕ}
  {C D : ∀ a, Fin (n a) → Fin (n a) → ℚ}

@[fun_prop] theorem mass_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => mass (C a)) e encRat := by
  have h : ComputableInPolyTime (fun W : RatTable => (W.rows.map List.sum).sum)
      RatTable.enc encRat := by polytime
  refine (h.comp hc).of_enc_eq fun a => ?_
  simp [Table.table,RowTable.ofMatrix,List.map_ofFn,List.sum_ofFn,Function.comp_def,mass]

@[fun_prop] theorem scale_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => scale (C a)) e encRat := by
  have h : ComputableInPolyTime
      (fun W : RatTable => 1 + (W.rows.map fun row => (row.map fun q => q⁻¹).sum).sum)
      RatTable.enc encRat := by polytime
  refine (h.comp hc).of_enc_eq fun a => ?_
  simp [Table.table,RowTable.ofMatrix,List.map_ofFn,List.sum_ofFn,Function.comp_def,scale]

@[fun_prop] theorem precision_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => precision (C a) (D a)) e encRat := by
  polytime [precision]

@[fun_prop] theorem bound_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => bound (C a) (D a)) e encRat := by
  polytime [bound,capScale,padding]

def fallback (k : ℕ) (w : Option RatTable) :=
  w.elim (RowTable.tabulate k k fun _ _ => (0:ℚ)) id

theorem fallback_eq {k : ℕ} (w : Option (Fin k → Fin k → ℚ)) :
    fallback k (w.map Table.table) = Table.table (w.getD 0) := by
  cases w with
  | none => exact MatrixAlgorithms.Rational.Binary.tabulate_ofMatrix _ _ (fun _ _ => rfl)
  | some u => rfl

theorem point_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => Table.table (point (C a) (D a))) e RatTable.enc := by
  have hn : ComputableInPolyTime n e encUnary := by
    change ComputableInPolyTime (fun a => (Table.table (C a)).numRows) e encUnary
    polytime
  let query a := solve (C a) (D a) (bound (C a) (D a)) (precision (C a) (D a))
  have h : ComputableInPolyTime (fun a => (query a).map Table.table) e
      (encSilentOption RatTable.enc) := solve_polyTime hc hd (bound_polyTime hc hd)
    (precision_polyTime hc hd)
  have p : ComputableInPolyTime (fun a => fallback (n a) ((query a).map Table.table)) e
      RatTable.enc := by polytime [fallback]
  exact p.of_enc_eq fun a => congrArg RatTable.enc (fallback_eq (query a)).symm


def pointBits {k : ℕ} (C D : Fin k → Fin k → ℚ) :=
  (RatTable.enc (Table.table (point C D))).length

theorem pointBits_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => pointBits (C a) (D a)) e encUnary :=
  (ComputableInPolyTime.encoding_length RatTable.enc).comp (point_polyTime hc hd)

theorem point_small {k : ℕ} (C D : Fin k → Fin k → ℚ) (i j : Fin k) :
    Small (point C D i j) (2 ^ pointBits C D) := by
  have h : point C D i j ∈ (Table.table (point C D)).rows.getD i.val [] := by
    simp [Table.table,RowTable.ofMatrix,List.getD_eq_getElem?_getD,List.mem_ofFn]
  have a := RatTable.natAbs_num_and_den_lt_two_pow_enc
    (M := Table.table (point C D)) (j := i.val) h
  exact ⟨a.1.le,a.2.le⟩

/-- A worst-case random tape budget, computable from the input alone. -/
def coinCount {k : ℕ} (C D : Fin k → Fin k → ℚ) (t : ℕ) :=
  (67108864*t) * bitBound k (pointBits C D)

theorem coinCount_polyTime {t : α → ℕ}
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun a => coinCount (C a) (D a) (t a)) e encUnary := by
  have hn : ComputableInPolyTime n e encUnary := by
    change ComputableInPolyTime (fun a => (Table.table (C a)).numRows) e encUnary
    polytime
  have hb := pointBits_polyTime hc hd
  polytime [coinCount,bitBound,minorBits]

theorem coinCount_leaves_room {k : ℕ} {C D : Fin k → Fin k → ℚ}
    (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j) (hD : ∃ i j, i ≠ j ∧ 0 < D i j)
    (t : ℕ) : (67108864*t)*tapeLength (point C D) ≤ coinCount C D t := by
  have h := point_spec C D hc hd hD
  exact Nat.mul_le_mul_left _ (by
    simpa using tapeLength_le _ h.1.symm _ (point_small C D))

end SC.Solver
