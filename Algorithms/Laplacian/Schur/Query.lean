import Algorithms.Laplacian.Schur.Theory.Packed
import Algorithms.Solvers.Factorization.Operator

/-! A prepared exact factor solves any supported right-hand side.
Only the vector buffer is writable and the complete factor survives. -/
namespace GraphAlgorithms.Schur
open MatrixAlgorithms MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
open MatrixAlgorithms.Kernel Cslib.GenericRAM
open scoped Matrix
noncomputable section

variable {n w p u : ℕ} {s : D} {A : Mat n} {b : Vec n} {F : Factor n}

theorem query (sol : A *ᵥ correct F b = b) (args : Args s n n p u u)
    (sep : p+(cells F.ops F.pivot).length ≤ u) (room : u+n < 2^w)
    (mat : OutputsSlice s.mem p (cells F.ops F.pivot)) (input : Holds s u b) :
    ∃ t y, ExecWithin w applyStored s t (34*F.ops.length+13*n+26) ∧
      Writes w applyStored s u n ∧ OutputsSlice t.mem p (cells F.ops F.pivot) ∧
      Holds t u y ∧ A *ᵥ y = b ∧ Preserves s t ∧ Outside s t u n := by
  obtain ⟨t,run,writes,out,save,frame⟩ := stored_spec F.ops F.pivot b args sep room mat input
  exact ⟨t,correct F b,run,writes,keepSlice mat (fun _ hi => frame _ (by omega)),out,sol,save,frame⟩

theorem packed_query (h : Network A) (hb : ∃ x, A *ᵥ x = b) (args : Args s n n p u u)
    (sep : p+(cells (packed h).ops (packed h).pivot).length ≤ u) (room : u+n < 2^w)
    (mat : OutputsSlice s.mem p (cells (packed h).ops (packed h).pivot)) (input : Holds s u b) :
    ∃ t y, ExecWithin w applyStored s t (34*(raw A).ops.length+13*n+26) ∧
      Writes w applyStored s u n ∧ OutputsSlice t.mem p (cells (packed h).ops (packed h).pivot) ∧
      Holds t u y ∧ A *ᵥ y = b ∧ Preserves s t ∧ Outside s t u n :=
  query (packed_consistent h hb) args sep room mat input

end
end GraphAlgorithms.Schur
