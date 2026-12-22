import Algorithms.Graph.FairFlow.Theory.Dimensions

/-! Instruction counts for the residual game on resident matrices.
The input loader takes 129 instructions. Export of the length-prefixed
answer and the final halt take three more. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms.Order RAMLib.Weights
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

namespace Balance

abbrev rows (I : Type) [Fintype I] := Fintype.card (I × Bool)
def roundCount (r T : ℕ) := rounds (orderDepth r) T

def steps (I : Type) [Fintype I] (T : ℕ) := roundCount (rows I) T

def responseTime (_G : Network V E) (C : I → Finset V) :=
  50 + 4*Fintype.card V + 26*Fintype.card E + 32*testEntries C

def scoreTime (_G : Network V E) (C : I → Finset V) :=
  57 + 14*Fintype.card V + 23*Fintype.card E + 8*Fintype.card I + 32*testEntries C

def commitTime (_G : Network V E) (_C : I → Finset V) :=
  20 + 24*Fintype.card I + 13*Fintype.card E

def turnTime (G : Network V E) (C : I → Finset V) :=
  responseTime G C + (scoreTime G C + commitTime G C)

def initTime (_G : Network V E) (_C : I → Finset V) :=
  14 + 8*Fintype.card I + 4*Fintype.card E

def time (G : Network V E) (C : I → Finset V) (T : ℕ) :=
  initTime G C + (1+(steps I T*(turnTime G C+1+2)+2))

theorem turn_le {G : Network V E} {C : I → Finset V} {N : ℕ} (h : G.Dimensions C N) :
    turnTime G C + 1 + 2 ≤ 338*N := by
  obtain ⟨_,_,_,_,_⟩ := h
  unfold turnTime responseTime scoreTime commitTime
  omega

end Balance

def passCost (G : Network V E) (C : I → Finset V) (T : ℕ) := Balance.time G C T + 132

end GraphAlgorithms.Congestion.Network
