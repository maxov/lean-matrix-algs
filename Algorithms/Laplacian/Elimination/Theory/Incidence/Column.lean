import Algorithms.Laplacian.Elimination.Theory.SampledFactor
import Algorithms.Laplacian.Schur.Theory.ExactFactor

/-! Emit one operation per live copy, skipping ground. This lets the
machine avoid sorting or aggregating parallel edges. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
noncomputable section
open MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Finset
variable {n : ℕ} (a : Store (n+1)) (k : Fin n)

def copyOp (i : Fin (degree a.edges k.succ)) : Option (Edit n) :=
  let j := endpoint a.edges k.succ i
  if h : j = 0 then none else
    some ⟨j.pred h,k,weights a.edges k.succ i / a.pivot k.succ,
      fun eq => (endpoint_ok a.edges k.succ i).1 (by simpa using congrArg Fin.succ eq)⟩

def rawColumn := (List.finRange (degree a.edges k.succ)).filterMap (copyOp a k)

theorem raw_size : (rawColumn a k).length ≤ degree a.edges k.succ :=
  (List.length_filterMap_le _ _).trans (List.length_finRange.le)

theorem copy_action (l : List (Fin (degree a.edges k.succ))) (x : Vec n) (j : Fin n) :
    MatrixAlgorithms.SparseFactor.run (l.filterMap (copyOp a k)) x j = x j +
      ((l.map fun i => if endpoint a.edges k.succ i = j.succ then weights a.edges k.succ i
        else 0).sum / a.pivot k.succ) * x k := by
  induction l generalizing x with
  | nil => simp [MatrixAlgorithms.SparseFactor.run]
  | cons i l ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases eq : endpoint a.edges k.succ i using Fin.cases with
    | zero =>
      rw [show copyOp a k i = none by simp [copyOp,eq]]
      simpa [Ne.symm (Fin.succ_ne_zero j)] using ih x
    | succ b =>
      have ne : b ≠ k := fun h => (endpoint_ok a.edges k.succ i).1 (eq.trans (congrArg Fin.succ h))
      let e : Edit n := ⟨b,k,weights a.edges k.succ i / a.pivot k.succ,ne⟩
      rw [show copyOp a k i = some e by simp [copyOp,eq,e]]
      change MatrixAlgorithms.SparseFactor.run (l.filterMap (copyOp a k)) (e.apply x) j = _
      rw [ih]
      by_cases h : b = j
      · subst j; simp [Edit.apply,e,Ne.symm ne,add_div,add_mul,add_assoc]
      simp [Edit.apply,e,Ne.symm ne,h,Ne.symm h]

theorem raw_action (nn : ∀ i, 0 ≤ a.diag i) :
    MatrixAlgorithms.SparseFactor.run (rawColumn a k) =
      MatrixAlgorithms.SparseFactor.run ((a.column k.succ).filterMap project) := by
  have net : Network a.mat := system_network _ _ nn
  rw [a.column_eq _ net,project_column]
  funext x j
  rw [run_edits,rawColumn,copy_action]
  have total : ((List.finRange (degree a.edges k.succ)).map fun i =>
      if endpoint a.edges k.succ i = j.succ then weights a.edges k.succ i else 0).sum =
      a.incident k.succ j.succ := by
    rw [Store.incident,← List.sum_toFinset _ (List.nodup_finRange _)]
    simp
  rw [total,a.incident_eq,a.pivot_eq]
  by_cases h : j = k
  · simp [weight,coeff,h]
  simp [weight,coeff,h,Ne.symm h,GraphAlgorithms.Schur.restrict,net.symm k.succ j.succ,neg_div]

theorem transpose_action {u v : List (Edit n)}
    (same : MatrixAlgorithms.SparseFactor.run u = MatrixAlgorithms.SparseFactor.run v) :
    MatrixAlgorithms.SparseFactor.run (transposed u) = MatrixAlgorithms.SparseFactor.run (transposed v) := by
  funext x i
  have eq := congrArg (fun f : Vec n → Vec n => dotProduct (f (Pi.single i 1)) x) same
  simpa only [adjoint,single_dotProduct,one_mul] using eq

end
end GraphAlgorithms.Elim.Incidence
