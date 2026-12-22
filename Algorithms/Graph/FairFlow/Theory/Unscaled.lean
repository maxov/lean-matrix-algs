import Algorithms.Graph.FairFlow.Theory.TestLevels

/-! Both orientations of the signed test system have the same entry
order. One gather from the seed costs supplies both denominators. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  (G : Network V E) (C : I → Finset V) (s : V)

def rowOrder (I : Type) [Fintype I] : Fin (Fintype.card (Option I)) ≃ Option I :=
  Equiv.ofBijective rowAt ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowAt_inj,Fintype.card_fin _⟩)

def unscaled := COO.system (fun j : I × Bool => C j.1) (fun j => signOf j.2 / 2)

def costIndex (k : Fin (Fintype.card ((j : I × Bool) × ↥(C j.1)))) :=
  let entry := (Fintype.equivFin ((j : I × Bool) × ↥(C j.1))).symm k
  (rowOrder I).symm (some entry.1.1)

theorem scale_entries :
    (fun i => (unscaled C).value i / (G.seedCosts C s ∘ costIndex C) i) =
      (G.balanceTable C).value := by
  funext k
  let j := ((Fintype.equivFin ((j : I × Bool) × ↥(C j.1))).symm k).1
  have atRow : rowAt (costIndex C k) = some j.1 :=
    (rowOrder I).apply_symm_apply (some j.1)
  change signOf j.2 / 2 / G.cut (seedCandidate C s (rowAt (costIndex C k))) =
    signOf j.2 / (2*G.cut (C j.1))
  rw [atRow,seedCandidate,div_div]

end GraphAlgorithms.Congestion.Network
