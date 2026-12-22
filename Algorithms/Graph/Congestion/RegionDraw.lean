import Algorithms.Foundations.Probability.TapeSuffix
import Algorithms.Graph.Congestion.StartLevel
import Algorithms.Foundations.Recursion.Pending

/-! Every pending region carries the suffix determined by its remaining
depth. This also holds after a sibling finishes or a branch stops early. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open RAMLib Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {ps : List (V → V)} {b k d : ℕ} {A : Finset V}
    {t : Fin (depth b) → Draw V b k} {x : Region V b k}
    {xs : List (Region V b k)} {ys : List (V × List V)}

theorem Reached.suffix (reach : Reached G ps (root t) (x::xs) ys) :
    SC.TapeSuffix t x.draws := by
  obtain ⟨i,eq⟩ := reach
  have h := (G.walk ps b k).pending (x := root t) (fun a => SC.TapeSuffix t a.draws)
    (.refl _) (by
      rintro ⟨_|n,B,u⟩ ok y mem
      · simp [walk,expandRegion] at mem
      simp only [walk,expandRegion] at mem
      split at mem
      · contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      split at mem <;> rcases mem with rfl|rfl
      all_goals first | exact ok.tail | exact .empty _ _) i
  rw [eq] at h
  exact h x (List.mem_cons_self ..)

theorem Reached.draw {u : Fin (d+1) → Draw V b k}
    (reach : Reached G ps (root t) (Region.mk (d+1) A u::xs) ys) :
    ∃ j : Fin (depth b), j.val = depth b-(d+1) ∧ u 0 = t j :=
  ⟨_,rfl,reach.suffix.head⟩

def visits (G : Network V E) (ps : List (V → V)) (x : Region V b k) :=
  (G.trial ps b k x.remaining x.vertices x.draws).2

theorem child_visits (a y : Region V b k) (child : y ∈ ((G.walk ps b k).expand a).1) :
    ∀ U ∈ visits G ps y, U ∈ visits G ps a := by
  rcases a with ⟨_|n,B,u⟩
  · simp [walk,expandRegion] at child
  simp only [walk,expandRegion] at child
  split at child
  · contradiction
  next ne =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at child
    simp only [visits,trial,ne,ite_false,assemble]
    split at child <;> rename_i test <;> rcases child with rfl|rfl
    all_goals simp [test,terminal,trial]
    all_goals grind

theorem Reached.visit {u : Fin (d+1) → Draw V b k}
    (reach : Reached G ps x (Region.mk (d+1) A u::xs) ys)
    (pos : 0 < G.weight (last id ps) A) : A ∈ visits G ps x := by
  obtain ⟨i,eq⟩ := reach
  have h := (G.walk ps b k).pending (x := x) (fun a => ∀ U ∈ visits G ps a, U ∈ visits G ps x)
    (fun _ mem => mem) (fun a ok y mem U hy => ok U (child_visits a y mem U hy)) i
  rw [eq] at h
  apply h _ (List.mem_cons_self ..) A
  simp only [visits,trial,pos.ne',ite_false,assemble]
  split <;> simp

end GraphAlgorithms.Congestion.Network.Traversal
