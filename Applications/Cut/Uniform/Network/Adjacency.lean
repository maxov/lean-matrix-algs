import Applications.Cut.Uniform.Network.Theory.Ground
import Algorithms.Cut.Common.Theory.FiniteSum
import Algorithms.Graph.Basic.Theory

/-! Row totals of the ground-state adjacency matrix are sums over the
two endpoint columns of an edge list. -/
noncomputable section
namespace UniformCut.Ground
open MatrixAlgorithms CutCertificate
variable {n m : ℕ}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

theorem row_total (src dst : Fin m → Fin n) (x : Vec m) (i : Fin n) :
    total vs (Ground.adj es src dst x i) = (GraphAlgorithms.Graph.gather src x +
      GraphAlgorithms.Graph.gather dst x) i := by
  unfold Ground.adj
  rw [total_swap,total_finRange,Pi.add_apply,GraphAlgorithms.Graph.gather,
    GraphAlgorithms.Graph.gather,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [total_finRange]
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib]
  simp [Ground.delta,mul_ite]

end UniformCut.Ground
