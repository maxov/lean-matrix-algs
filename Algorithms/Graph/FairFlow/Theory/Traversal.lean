import Algorithms.Graph.FairFlow.Theory.Explore

/-! The spanning search as one traversal. Give every vertex a root
ticket and each orientation of every edge a discovery ticket. Only a
fresh discovery along an edge emits a record. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : Network V E)

abbrev Ticket (V E : Type) := V ⊕ (E × Bool)

def search : Search V (Ticket V E) (E × Bool) where
  target := Sum.elim id G.child
  expand v := (G.adjacency v).map Sum.inr
  report := Sum.elim (fun _ => none) some

def roots (V E : Type) [Fintype V] : List (Ticket V E) := (stackOrder V).map Sum.inl

def searchSteps (_G : Network V E) := Fintype.card V + 2*Fintype.card E

theorem search_budget : G.search.budget ∅ (roots V E) = G.searchSteps := by
  simp [Search.budget,roots,stackOrder_length,search,G.adjacency_spec.2,searchSteps]

omit [Fintype V] in
theorem search_visit (n : ℕ) (A : Finset V) (xs : List (E × Bool)) (vs : List V) :
    G.search.visit n A (xs.map Sum.inr ++ vs.map Sum.inl) = G.explore G.adjacency n A xs vs := by
  induction n generalizing A xs vs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        rw [explore,List.map_nil,List.nil_append,List.map_cons,Search.visit]
        change (if v ∈ A then G.search.visit n A (vs.map Sum.inl) else
          G.search.visit n (insert v A) ((G.adjacency v).map Sum.inr ++ vs.map Sum.inl)) = _
        split
        · exact ih A [] vs
        exact ih _ _ _
    | cons x xs =>
      rw [explore,List.map_cons,List.cons_append,Search.visit]
      dsimp only
      change (if G.child x ∈ A then _ else
        x :: G.search.visit n (insert (G.child x) A)
          ((G.adjacency (G.child x)).map Sum.inr ++ (xs.map Sum.inr ++ vs.map Sum.inl))) = _
      rw [← List.append_assoc,← List.map_append,ih,ih]

theorem visit_spanning : G.search.visit G.searchSteps ∅ (roots V E) = G.spanning :=
  G.search_visit _ ∅ [] (stackOrder V)

variable [DecidableEq E]

def searchNext : Ticket V E → Option (Ticket V E)
  | .inl _ => none
  | .inr x => (Buckets.pointers G.parent (pairedOrder E) x).map Sum.inr

omit [Fintype V] in
theorem search_linked (v : V) : Buckets.Chain G.searchNext (G.search.expand v) :=
  (Buckets.linked_group G.parent (pairedOrder_nodup _) v).map Sum.inr (fun _ => rfl)

theorem search_pending : Search.Pending G.searchNext (roots V E) (roots V E) := by
  apply Search.Pending.singletons
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  rfl

end GraphAlgorithms.Congestion.Network
