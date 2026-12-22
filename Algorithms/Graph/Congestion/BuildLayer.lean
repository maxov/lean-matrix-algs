import Algorithms.Matrix.Indexed.Stream
import Algorithms.Graph.Congestion.Projection
import Algorithms.Graph.Congestion.Theory.Meter

/-! A projection stack starts empty. Each live round runs two weighted
scatters and appends the resulting sparse operator. Every preceding
layer remains available to the next sign vector. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms SC
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) (A : Finset V) (w : ℕ)

abbrev Stack := List (Layer A.card (G.entryLimit A))

def LayerHistory (s : Position V) (ls : G.Stack A) :=
  ∀ ε, COO.pack A (projection s.rows ε) =
    ls.foldl Layer.eval (COO.pack A (fun v => sg (ε v)))

def layerMassCost (xs : List (Shipment V)) :=
  MatrixAlgorithms.Indexed.streamCost A xs Prod.fst +
    MatrixAlgorithms.Indexed.streamCost A xs (fun e => e.2.1)

def compiled (d : V → ℝ) (xs : List (Shipment V))
    (size : xs.length ≤ A.card + (live (G.induced A).cap).card) :
    Layer A.card (G.entryLimit A) :=
  ⟨_,(stream_size A d xs).trans (by unfold entryLimit; omega),
    COO.ofStream A A (projectionStream A d xs)⟩

def AppendRun (s t : Position V) (ls next : G.Stack A) (cost : ℕ) :=
  (t = s ∧ next = ls ∧ cost = 0) ∨
    ∃ (xs : List (Shipment V)) (size : xs.length ≤ A.card + (live (G.induced A).cap).card)
      (d : V → ℝ),
      t.rows = diffuse d (completeMatching d (shipments xs)) s.rows ∧
      MatrixAlgorithms.Indexed.StreamRun A xs Prod.fst (fun e => e.2.2) w ∧
      MatrixAlgorithms.Indexed.StreamRun A xs (fun e => e.2.1) (fun e => e.2.2) w ∧
      next = ls ++ [G.compiled A d xs size] ∧ cost = layerMassCost A xs

variable {G A w} {s t : Position V} {P : V → V} {φ T : ℝ} {ε : V → Bool}
  {ls : G.Stack A}

theorem Play.append_run (ok : G.Play P A φ T s ε t) (sub : s.active ⊆ A)
    (g : G.Game P A φ T) (hist : G.LayerHistory A s ls)
    (wide : 8 ≤ w) (room : 3*G.entryLimit A + 2*A.card + 6 < 2^w) :
    ∃ (next : G.Stack A) (cost : ℕ), G.AppendRun A w s t ls next cost ∧
      G.LayerHistory A t next ∧ next.length ≤ ls.length+1 ∧ cost ≤ G.projectionCost A := by
  rcases ok with ⟨_,rfl⟩|⟨_,K,r,eq⟩
  · exact ⟨ls,0,.inl ⟨rfl,rfl,rfl⟩,hist,Nat.le_succ _,Nat.zero_le _⟩
  obtain ⟨xs,size,rfl⟩ := r.stream
  let d := masked t.active (G.rootWeight P A)
  have space : 2*xs.length + A.card + 3 < 2^w := by unfold entryLimit at room; omega
  have ne : 0 < A.card := by
    by_contra! empty
    have z := g.pos
    simp [weight,card_eq_zero.mp (Nat.eq_zero_of_le_zero empty)] at z
  refine ⟨ls ++ [G.compiled A d xs size],layerMassCost A xs,.inr ⟨xs,size,d,eq,
    MatrixAlgorithms.Indexed.stream_run _ _ _ _ wide space,
    MatrixAlgorithms.Indexed.stream_run _ _ _ _ wide space,rfl,rfl⟩,?_,by simp,?_⟩
  · intro a
    rw [eq,projection_diffuse,List.foldl_append,← hist,List.foldl_cons,List.foldl_nil]
    exact (stream_product xs (r.subset.trans sub) r.joint _).symm
  · have l := MatrixAlgorithms.Indexed.stream_cost_le A xs Prod.fst
    have r := MatrixAlgorithms.Indexed.stream_cost_le A xs (fun e => e.2.1)
    unfold layerMassCost projectionCost entryLimit
    omega

end GraphAlgorithms.Congestion.Network
