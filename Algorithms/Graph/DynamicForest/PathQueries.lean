import Algorithms.Graph.DynamicForest.PathReplay
import Algorithms.Graph.Congestion.Theory.PathIndex

/-! Replay the link, cut and root queries of signed-flow extraction.
The encoded input includes the event list. This accounts for the
topology operations separately from computing the weighted updates. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open DynamicForest DynamicForest.Machine Finset Cslib.GenericRAM
open RAMLib.Algebraic.PathNode
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {b r : V → ℝ}

omit [DecidableEq V] in
theorem credit_size (b r : V → ℝ) (f : E → ℝ) :
    credit b r f ∅ ≤ 3*(Fintype.card V + Fintype.card E) := by
  have := card_le_univ (live b)
  have := card_le_univ (live r)
  have := card_le_univ (live f)
  simp only [credit,pending,sdiff_empty]
  omega

def pathCost (k n : ℕ) := batchCost k (9*n) (9*n*(1+3*k)) + 20

theorem path_program (labels : V ↪ Fin (Fintype.card V))
    (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    let n := Fintype.card V + Fintype.card E
    let k := n.log2+1
    let a := arena k labels
    let es := G.extractEvents b r f
    let ys := (G.indexedQueries k b r f).1
    Answers (G.successor f ∅) es ys ∧
      ∃ j, ExecutesSlice (width k) (replay.program 43)
        (entry a k (fun _ => 0) (fun _ => none) es) (replies a ys) j ∧
        j ≤ pathCost k n := by
  let n := Fintype.card V + Fintype.card E
  let k := n.log2+1
  let es := G.extractEvents b r f
  have size : n < 2^k := Nat.lt_log2_self
  have small : Fintype.card V < 2^k := (Nat.le_add_right ..).trans_lt size
  obtain ⟨_,legal,steps⟩ := runForest_spec (G.empty_forest f) le hb hr (le_refl _)
  change es.length ≤ 3*(G.extract b r f).2 at steps
  have cost : (G.extract b r f).2 ≤ 3*n := (extract_spec le hb hr).2.trans (credit_size ..)
  have count : es.length ≤ 9*n := by omega
  have fit : es.length ≤ 2^(2*k+10) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+4 ≤ 2*k+10))
    rw [pow_add]; omega
  have rep : Represents (G.successor f ∅) (fun _ => none) := by simp [Represents,successor]
  obtain ⟨ans,j,halt,limit,_⟩ := replay_spec legal rep (fun _ => 0) labels small fit
  have splices := (indexed_queries small le hb hr).2.2
  refine ⟨ans,j,halt,limit.trans (Nat.add_le_add_right ?_ _)⟩
  unfold batchCost
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)
    (Nat.mul_le_mul_left _ (splices.trans (Nat.mul_le_mul_right _ (by omega))))

end GraphAlgorithms.Congestion.Network
