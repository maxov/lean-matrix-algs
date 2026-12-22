import Algorithms.Graph.FairFlow.Theory.PassCost
import Algorithms.Graph.FairFlow.Theory.TreeCost
import Algorithms.Graph.FairFlow.Theory.Traversal

/-! Complete loop cost including the adjacency scan, spanning search, reverse traversal and the wrapper through halt. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]

namespace Balance

def extra (_G : Network V E) := 44+15*Fintype.card V+34*Fintype.card E

def setupTime (_G : Network V E) := (4+(1+(Fintype.card V*8+2)))+(4+(4*Fintype.card E+3))

def walkTime (G : Network V E) :=
  (Fintype.card (E × Bool)*30+2) + (G.searchSteps*36+2)

def finishTime (G : Network V E) := 12+(walkTime G+(G.spanning.length*24+2))

def repairTime (G : Network V E) (C : I → Finset V) (T L : ℕ) :=
  setupTime G + (1+(L*(time G C T + extra G+1+2)+2)) + finishTime G

end Balance

def repairCost (G : Network V E) (C : I → Finset V) (T L : ℕ) :=
  Balance.repairTime G C T L + 132

end GraphAlgorithms.Congestion.Network
