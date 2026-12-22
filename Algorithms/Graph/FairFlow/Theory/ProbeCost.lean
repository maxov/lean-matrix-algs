import Algorithms.Graph.FairFlow.Theory.PassCost

/-! Instruction bounds for the fair-flow probe on resident matrices.
Charge the larger of the two branches and allow all rounds, including
when a certificate stops the loop early. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

namespace Balance

def prepareTime (_G : Network V E) := 48 + 42*Fintype.card E

def testTime (_G : Network V E) (C : I → Finset V) :=
  206+24*Fintype.card V+228*Fintype.card E+32*testEntries C+
    19*(Fintype.card E*Nat.log 2 (Fintype.card E))

def acceptTime (_G : Network V E) (C : I → Finset V) :=
  86 + 15*Fintype.card V + 45*Fintype.card E + 32*Fintype.card I + 32*testEntries C

def rejectTime (_G : Network V E) :=
  127+119*Fintype.card V+93*Fintype.card E+19*(Fintype.card V*Nat.log 2 (Fintype.card V))

def exchangeTime (G : Network V E) (C : I → Finset V) :=
  testTime G C + (max (acceptTime G C) (rejectTime G)+3)

def playTime (G : Network V E) (C : I → Finset V) (T : ℕ) :=
  initTime G C + (1+(1+(steps I T*(exchangeTime G C+2)+2)))

def probeTime (G : Network V E) (C : I → Finset V) (T : ℕ) :=
  prepareTime G + playTime G C T

end Balance

def probeCost (G : Network V E) (C : I → Finset V) (T : ℕ) :=
  Balance.probeTime G C T

end GraphAlgorithms.Congestion.Network
