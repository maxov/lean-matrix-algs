import Algorithms.Graph.Congestion.Theory.Flow
import Algorithms.Foundations.Sequence.Buckets

/-! Scanning an edge appends two incidences to the bucket stacks.
Their order depends only on the supplied edge numbering. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} (G : Network V E)

def endpoint : E ⊕ E → V := Sum.elim G.src G.dst
def neighbor : E ⊕ E → V := Sum.elim G.dst G.src
def capacityAt : E ⊕ E → ℝ := Sum.elim G.cap G.cap

def Adjacency (q : Buckets V (E ⊕ E)) := q.Stores (fun _ => True) G.endpoint

namespace Incidences
open RAMLib.Sequence
variable {V E : Type} {m : ℕ} (order : Fin m ≃ E)

def history : ℕ → List (E ⊕ E)
  | 0 => []
  | i+1 => if h : i < m then .inr (order ⟨i,h⟩) :: .inl (order ⟨i,h⟩) :: history i else history i

theorem history_next (i : Fin m) : history order (i.val+1) =
    .inr (order i) :: .inl (order i) :: history order i.val := by rw [history,dite_eq_left i.isLt]

theorem seen (i : ℕ) (x : E) :
    (.inl x ∈ history order i ↔ (order.symm x).val < i) ∧
    (.inr x ∈ history order i ↔ (order.symm x).val < i) := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    rw [history]
    split
    next hi =>
      have eq : x = order ⟨i,hi⟩ ↔ (order.symm x).val = i := by
        rw [← Equiv.symm_apply_eq,Fin.ext_iff]
      simp [ih,eq]; omega
    rw [ih.1,ih.2]
    omega

theorem fresh (i : Fin m) :
    Sum.inl (order i) ∉ history order i.val ∧
    Sum.inr (order i) ∉ Sum.inl (order i) :: history order i.val := by
  simp [(seen order i.val (order i)).1,(seen order i.val (order i)).2]

theorem unique (i : ℕ) : (history order i).Nodup := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    rw [history]
    split
    next hi =>
      have h := fresh order ⟨i,hi⟩
      exact List.nodup_cons.mpr ⟨h.2,List.nodup_cons.mpr ⟨h.1,ih⟩⟩
    exact ih

theorem complete (i : E ⊕ E) : i ∈ history order m := by
  cases i with
  | inl x => exact (seen order m x).1.mpr (Fin.isLt _)
  | inr x => exact (seen order m x).2.mpr (Fin.isLt _)

theorem adjacency [DecidableEq V] (G : Network V E) :
    G.Adjacency (Buckets.group G.endpoint (history order m)) :=
  (Buckets.group_spec _ _ (unique order m)).change (fun i => iff_of_true trivial (complete order i))
    (fun _ _ => rfl)

def lists [DecidableEq V] (G : Network V E) (order : Fin m ≃ E) :=
  Buckets.group G.endpoint (history order m)

end Incidences
end GraphAlgorithms.Congestion.Network
