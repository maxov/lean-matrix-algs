import Algorithms.Graph.FairFlow.Theory.ProbeCost
import Algorithms.Graph.FairFlow.Theory.RepairCost

/-! Instruction budgets for the fair solver from prepared sparse tables
through halt. Every execution validates its answer and exports a bit,
the cut mask and the flow. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]

namespace Balance

def seedTime (C : I → Finset V) :=
  160+37*Fintype.card I+17*Fintype.card V+32*testEntries C

def startTime (_G : Network V E) (C : I → Finset V) := 8+6*Fintype.card E+seedTime C

def changeTime (V : Type) [Fintype V] := 9+7*Fintype.card V

def refineStepTime (G : Network V E) (C : I → Finset V) (T : ℕ) :=
  (6+probeTime G C T)+(changeTime V+1)

def refineTime (G : Network V E) (C : I → Finset V) (T M : ℕ) :=
  1+(M*(refineStepTime G C T+1+2)+2)

def seriesTime (G : Network V E) (C : I → Finset V) (T M : ℕ) :=
  refineTime G C T M+(6+probeTime G C T)

def demandTime (_G : Network V E) := 67+22*Fintype.card V+46*Fintype.card E

def dischargeTime (G : Network V E) (C : I → Finset V) (T L : ℕ) :=
  demandTime G+(4+(repairTime G C T L+(13+11*Fintype.card E)))

def coreTime (G : Network V E) (C : I → Finset V) (T L M : ℕ) :=
  startTime G C + max (seriesTime G C T M + dischargeTime G C T L + 1) (31+40*Fintype.card E)

def validationTime (_G : Network V E) := 111+33*Fintype.card V+79*Fintype.card E

def outputTime (G : Network V E) := validationTime G+(16+7*Fintype.card V)

end Balance

def fairCost (G : Network V E) (C : I → Finset V) (T L M : ℕ) :=
  Balance.coreTime G C T L M + Balance.outputTime G + 130

end GraphAlgorithms.Congestion.Network
