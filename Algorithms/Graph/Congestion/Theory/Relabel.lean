import Algorithms.Graph.Congestion.Theory.Transfer

/-! A hierarchy step depends only on membership, including when
the representative names for the new blocks change. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type} {P Q R : V → V}

def SamePartition (P Q : V → V) := ∀ x y, P x = P y ↔ Q x = Q y

theorem SamePartition.symm (h : SamePartition P Q) : SamePartition Q P :=
  fun x y => (h x y).symm

theorem SamePartition.block_eq [Fintype V] [DecidableEq V] (h : SamePartition P Q) (x : V) :
    block P (P x) = block Q (Q x) := by
  ext v
  simp only [mem_block,h v x]

theorem SamePartition.refine (h : SamePartition Q R) (P : V → V) :
    SamePartition (refineBy P Q) (refineBy P R) := by
  intro x y
  rw [refine_eq,refine_eq,h x y]

variable [DecidableEq V] [Fintype E]

theorem SamePartition.degree (h : SamePartition Q R) (G : Network V E) :
    G.degree Q = G.degree R := by
  funext v
  simp only [Network.degree,h _ _]

theorem Network.Step.relabel [Fintype V] {G : Network V E} {α β : ℝ}
    (step : G.Step α β P Q) (h : SamePartition Q R) : G.Step α β P R := by
  constructor
  · intro d agree bd
    rw [← (h.refine P).degree] at bd
    exact step.mix d (agree.coarsen fun x y => (h x y).mpr) bd
  obtain ⟨r,ok,flow⟩ := step.move
  exact ⟨r,ok,by rwa [← h.degree]⟩

end GraphAlgorithms.Congestion
