import Algorithms.Matrix.Indexed.WeightedScatter
import Algorithms.Matrix.Sparse.Theory.Support
import Algorithms.Matrix.Sparse.Theory.Scatter
import Mathlib.Algebra.BigOperators.Fin

/-! Weighted scatter into a prescribed local table. Repeated input
records are allowed. The program receives the retained records and
their local keys. The projection of the ambient sum agrees on every
local key, even if some input records have been omitted. -/
noncomputable section
namespace MatrixAlgorithms.Indexed
open Finset Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {I K : Type} [DecidableEq K] (A : Finset K) (xs : List I)
  (key : I → K) (val : I → ℝ)

def localRecords := xs.filter fun x => decide (key x ∈ A)

def stream : Updates where
  m := (localRecords A xs key).length
  n := A.card
  index i := A.equivFin ⟨key ((localRecords A xs key).get i),
    of_decide_eq_true (List.mem_filter.mp (List.get_mem _ i)).2⟩
  values i := val ((localRecords A xs key).get i)

theorem scatter_local (u : K) (m : u ∈ A) :
    (COO.scatter (localRecords A xs key) key val).1 u = (COO.scatter xs key val).1 u := by
  simp only [COO.scatter_spec,localRecords]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons,List.sum_cons,ih]
    next off =>
      have ne : u ≠ key x := fun eq => off (decide_eq_true (eq ▸ m))
      simp only [List.map_cons,List.sum_cons,ite_eq_right ne,zero_add,ih]

theorem stream_result :
    result (stream A xs key val) = List.ofFn (COO.pack A (COO.scatter xs key val).1) := by
  apply congrArg List.ofFn
  funext j
  let u := (A.equivFin.symm j).val
  change scattered (stream A xs key val).index (stream A xs key val).values 0 j =
    (COO.scatter xs key val).1 u
  rw [← scatter_local A xs key val u (A.equivFin.symm j).property,COO.scatter_spec]
  conv_rhs => rw [← List.ofFn_get (localRecords A xs key),List.map_ofFn,List.sum_ofFn]
  have eq (v : ↥A) : j = A.equivFin v ↔ u = v.val := by
    rw [← A.equivFin.symm.injective.eq_iff,Equiv.symm_apply_apply,Subtype.ext_iff]
  simp [scattered,stream,eq]

def streamCost := 4*A.card + 11*(localRecords A xs key).length + 18

def StreamRun (w : ℕ) :=
  ExecutesSlice (M := real) w (weighted.program 5)
    (.initList (.inl 0) (updatesEnc.encode (stream A xs key val)))
    (vectorEnc.encode (List.ofFn (COO.pack A (COO.scatter xs key val).1)))
    (streamCost A xs key)

theorem stream_cost_le : streamCost A xs key ≤ 4*A.card + 11*xs.length + 18 := by
  have h : (localRecords A xs key).length ≤ xs.length := List.length_filter_le _ _
  unfold streamCost; omega

theorem stream_run {w : ℕ} (wide : 8 ≤ w) (room : 2*xs.length + A.card + 3 < 2^w) :
    StreamRun A xs key val w := by
  have fit : dest (stream A xs key val) + (stream A xs key val).n < 2^w := by
    have h : (localRecords A xs key).length ≤ xs.length := List.length_filter_le _ _
    simp only [dest,stream]
    omega
  obtain ⟨_,run,out,_⟩ := weighted_spec (stream A xs key val) rfl (initial_slice _) fit
  rw [stream_result] at out
  exact out.halt run ((by decide : weighted.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

end MatrixAlgorithms.Indexed
