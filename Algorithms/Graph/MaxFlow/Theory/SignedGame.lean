import Algorithms.Graph.MaxFlow.Theory.SparseGame
import Algorithms.Matrix.Sparse.Theory.Reindex

/-! Number the saddle columns in the same physical order as the balance
solver. Each test has two consecutive signs, with tests stacked by level
and block label. This allows sharing offsets and dual prices directly. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open MatrixAlgorithms LevelOrder
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    (G : Network V E) (ps : List (V → V))

def signedPermutation (I : Type) [Fintype I] : Equiv.Perm (I × Bool) :=
  (Fintype.equivFin _).trans (signedOrder _).symm

theorem signed_flatten (y : I × Bool → ℝ) :
    COO.flatten (y ∘ signedPermutation I) = signedVector y := by
  funext j
  simp [COO.flatten,signedPermutation,signedVector]

def address : Equiv.Perm (Fin (Fintype.card (Signed ps))) :=
  (signedOrder _).symm.trans ((Equiv.prodCongr (decode V ps.length) (Equiv.refl Bool)).trans
    (Fintype.equivFin _))

def orderedTable (ab : Bool) :=
  (table G ps ab).reindex (Equiv.refl _) (address ps)

theorem ordered_entry (ab : Bool) (q : ℝ) (e : E) (j : Signed ps) :
    (orderedTable G ps ab).matrix (Fintype.equivFin E e) (Fintype.equivFin _ j) =
      transform ab (coefficient G (tests ps) q e (signedPermutation _ j)) := by
  have eq (i k) : (orderedTable G ps ab).matrix i k =
      (table G ps ab).matrix i (address ps k) := by
    simp [orderedTable,COO.reindex,COO.matrix,Equiv.eq_symm_apply]
  rw [eq]
  let k := signedPermutation _ j
  exact table_entry G ps ab q e ((decode V ps.length k.1),k.2)

omit [DecidableEq V] [Fintype E] in
theorem address_val (i : Fin ps.length) (v : V) (b : Bool) :
    ((address ps).symm (Fintype.equivFin _ ((i,v),b))).val =
      ((Fintype.equivFin V v).val + Fintype.card V * i.val)*2 + b.toNat := by
  rw [address,Equiv.symm_trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,
    Equiv.symm_apply_apply]
  exact congrArg (fun n => n*2+b.toNat) (LevelOrder.number i v)

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
