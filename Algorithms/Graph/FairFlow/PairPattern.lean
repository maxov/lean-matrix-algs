import Algorithms.Matrix.Indexed.PairTable
import Algorithms.Graph.FairFlow.OwnerTables

/-! Each physical row numbered r > 0 expands to signed rows
2(r-1) and 2(r-1)+1. Both gather the cost at r. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.COO MatrixAlgorithms.Workspace
open MatrixAlgorithms.Indexed.PairRows
variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
  {C : I → Finset V} (o : Layered C J) (u : V)

theorem signed_column (c : Part) (f : Fin (Fintype.card (I × Bool)) × Fin (Fintype.card V) → ℕ ⊕ ℝ)
    (eq : ∀ i v, c.pair (-(1/2)) (1/2) ((rowOrder I).symm (some i),v) =
      [f (signedOrder I (i,false),v), f (signedOrder I (i,true),v)]) :
    Indexed.PairRows.column c (-(1/2)) (1/2) (seedPositions o u) = (signedPositions o u).map f := by
  have take (i : Option I) (v : Fin (Fintype.card V)) :
      keep ((rowOrder I).symm i,v) = i.isSome := by
    change decide (¬ ((rowOrder I).symm i).val = 0) = _
    have h := rowOrder_zero ((rowOrder I).symm i)
    rw [Equiv.apply_symm_apply] at h
    cases i with
    | none => exact decide_eq_false (not_not.mpr (h.mp rfl))
    | some => exact decide_eq_true (fun e => Option.some_ne_none _ (h.mpr e))
  unfold signedPositions Indexed.PairRows.column
  induction seedPositions o u with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨r,v⟩
    obtain ⟨_|i,rfl⟩ := (rowOrder I).symm.surjective r
    · simp [-one_div,take,List.product_cons,signedEntry,ih]
    simp [-one_div,take,List.product_cons,signedEntry,eq,ih]

theorem paired_keys :
    Output.keys.cells (1/2) (seedPositions o u) = costCells o u := by
  apply signed_column o u .key (fun x => .inl (seedIndex (I := I) x.1).val)
  simp [Part.pair,seedIndex]

theorem paired_count :
    ((seedPositions o u).filter keep).length*2 = (signedPositions o u).length := by
  have h := congrArg List.length (paired_keys o u)
  simpa only [Output.cells,column_length,costCells,List.length_map] using h

theorem paired_matrix :
    Output.matrix.cells (1/2) (seedPositions o u) = signedCells o u := by
  have row := signed_column o u .row (fun x => .inl x.1.val) (by
    simp [Part.pair,signedOrder_val,← testNumber_succ])
  have col := signed_column o u .col (fun x => .inl x.2.val) (fun _ _ => rfl)
  have wt := signed_column o u .weight
    (fun x => .inr (signedVector (fun i : I × Bool => signOf i.2 / 2) x.1)) (by
      simp [Part.pair,signedVector,signOf,neg_div])
  simp only [Output.cells,payload,paired_count,row,col,wt,signedCells,coordinateCells]

end GraphAlgorithms.Congestion.Network.Balance
