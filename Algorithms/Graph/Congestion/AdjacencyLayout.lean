import Algorithms.Graph.Congestion.Theory.Adjacency
import Algorithms.Machine.Traversal.BuildBuckets

/-! One head word per vertex and two three-cell nodes per input
edge. Both incidences are inserted, including when they share a head. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Incidences
open RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
variable {V E : Type} {n m w a : ℕ} (e : V ≃ Fin n) (order : Fin m ≃ E)

def slot (a : ℕ) (n : ℕ) : E ⊕ E → ℕ
  | .inl i => a+n+6*(order.symm i).val
  | .inr i => a+n+6*(order.symm i).val+3

def row (a : ℕ) (v : V) := a+(e v).val

def limit (a n m : ℕ) := a+n+6*m

theorem space (fit : limit a n m < 2^w) :
    BucketTable.Space w a (limit a n m) (row e a) (slot order a n) := by
  refine ⟨fit,fun _ _ eq => e.injective (Fin.ext (Nat.add_left_cancel eq)),?_,?_,?_,?_⟩
  · intro v; unfold row limit; omega
  · rintro (i|i) <;> simp only [slot,limit] <;> omega
  · rintro v (i|i) <;> simp only [row,slot] <;> omega
  rintro (i|i) (j|j) ne
  all_goals
    simp only [slot]
    by_cases h : (order.symm i).val = (order.symm j).val
    · have := order.symm.injective (Fin.ext h)
      subst j
      first | exact (ne rfl).elim | omega
    omega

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

end GraphAlgorithms.Congestion.Network.Incidences
