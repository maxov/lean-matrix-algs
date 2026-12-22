import Algorithms.Graph.FairFlow.BuildInput

/-! The register header is determined by the dimensions, the number of
memberships and the solver settings. It needs no parent or owner arrays. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib
variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]

def solverHeader (n m r levels entries N T L M : ℕ) (δ c : ℝ) :=
  let init := passHeader n m (r*2) T
  let repair := repairHeader init n (14*m) N L 1
  let fair := fairHeader repair (r+1) M δ c
  tableHeader fair n m (m*3) ((levels+1)*(n+1)) (2*entries) N

theorem layout_header (G : Network V E) (C : I → Finset V) (o : COO.Layered C J)
    (N T L M : ℕ) (u : V) (δ c : ℝ) :
    layoutArgs G C o N T L M u δ c =
      solverHeader (Fintype.card V) (Fintype.card E) (Fintype.card I) (Fintype.card J)
        (testEntries C) N T L M δ c := by
  rw [layoutArgs,endpoint_length,owner_length,nz,balance_size,fairArgs,Fintype.card_option,
    repairArgs,ForestScan.arcs_length,args,rows,Fintype.card_prod,Fintype.card_bool]
  rfl

end GraphAlgorithms.Congestion.Network.Balance
