import Algorithms.Graph.Congestion.EngineBorrow

/-! The empty directory is all words. Only the last cell of each
three-cell edge record is a field element. This pattern is the same
for every regional ordering of the slots. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {l : LayoutData V E} {b w p q n : ℕ} {f : E → ℝ} {bals targets : V → ℝ}
    {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
    {mem : ℕ → ℕ ⊕ ℝ}
local notation "B" => pathWidth V
local notation "W" => width V E
local notation "L" => layout (pathWidth V) vertices edges

open BucketTable

def LayoutData.nodes (l : LayoutData V E) := l.buckets+span l.tree

theorem empty_queue (G : Network V E) {i : ℕ} (hi : i < (L).stack) :
    BucketTable.image (L).row (L).slot (tag G L (G.pool 0)) (magnitude (G.pool 0))
      (G.pool 0).queues (links G 0) i =
      if (L).nodes ≤ i ∧ (i-(L).nodes)%3 = 2 then .inr 0 else .inl 0 := by
  let l := L
  have inj := (space vertices edges).pool.inj
  have slot (e : E) : l.slot e = l.nodes+3*(edges e).val := rfl
  change i < l.nodes+3*Fintype.card E at hi
  by_cases hit : ∃ a, location l.row l.slot a = i
  · obtain ⟨a,rfl⟩ := hit
    unfold BucketTable.image
    rw [inj.extend_apply]
    rcases a with v|⟨e,j⟩
    · have lt : l.row v < l.nodes := Nat.add_lt_add_left (id_lt l v) _
      rw [ite_eq_right (fun h => lt.not_ge h.1)]
      simp [content,pool,flowStack_zero,Buckets.group,addressOf]
    have pos : location l.row l.slot (.inr (e,j)) = l.nodes+3*(edges e).val+j.val := rfl
    have key : (location l.row l.slot (.inr (e,j))-l.nodes)%3 = j.val := by
      rw [pos]
      omega
    have low : l.nodes ≤ location l.row l.slot (.inr (e,j)) := by rw [pos]; omega
    change _ = if l.nodes ≤ location l.row l.slot (.inr (e,j)) ∧
      (location l.row l.slot (.inr (e,j))-l.nodes)%3 = 2 then _ else _
    simp only [key,low,true_and]
    fin_cases j <;> simp [content,links,pool,tag,magnitude,flowStack_zero,
      Buckets.pointers,addressOf]
  unfold BucketTable.image
  rw [Function.extend_apply' _ _ i hit,ite_eq_right]
  intro h
  have low : l.nodes ≤ i := h.1
  have onto := ((Fintype.bijective_iff_injective_and_card edges).mpr
    ⟨edges.injective,(Fintype.card_fin _).symm⟩).2
  obtain ⟨e,eq⟩ := onto ⟨(i-l.nodes)/3,by omega⟩
  apply hit
  refine ⟨.inr (e,⟨(i-l.nodes)%3,by omega⟩),?_⟩
  change l.slot e+(i-l.nodes)%3 = _
  rw [slot,eq]
  simp only
  omega

end GraphAlgorithms.Congestion.Network.Extractor
