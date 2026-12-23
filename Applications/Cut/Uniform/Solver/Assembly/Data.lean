import Applications.Cut.Uniform.Network.Adjacency
import Applications.Cut.Uniform.Game.Pricing
import Algorithms.Graph.Incidence.Degree

/-! The degree used by the occupation iteration is half the sum of
incident prices. Both endpoints count, even for repeated edges. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms CutCertificate Sides RealCut
variable {n m q k : ℕ} {T : Type}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

namespace Numerical.Board
variable (b : Board n m (Fin q) (Fin k)) (s : PricedState.State n m (Fin q) T)

def prices := PricedState.prices b.G b.is b.ls b.owner b.t s

theorem price_nonneg (e : Fin m) : 0 ≤ b.prices s e := by
  let u := clipped b
  let g := graph b.G b.edges
  have pos := Clipping.positive b.cert
  have good := (Persistent.test_laws g b.conn pos b.test).1
  have eq := Metered.price_spec g b.layout u (uniform es) (PricedState.shares b.is s) e
  change 2*b.prices s e = _ at eq
  have nonempty : tests es b.is ≠ [] := by
    have hm := e.isLt
    simp [tests]
    omega
  have h := Weights.positive_sum nonempty s.positive
  have nn (i) : 0 ≤ PricedState.shares b.is s i :=
    mul_nonneg (inv_nonneg.mpr h.le) (s.positive i).le
  have rhs := total_nonneg (tests es b.is)
    (fun i => PricedState.shares b.is s i * Persistent.tests vs es b.G.src b.G.dst u b.test i e)
    (fun i => mul_nonneg (nn i) (good i e))
  have uni : 0 ≤ uniform es e := by unfold uniform; positivity
  linarith

def priceGraph : GraphAlgorithms.Graph n m :=
  ⟨b.G.src,b.G.dst,b.prices s,b.price_nonneg s⟩

theorem half_degree :
    (1/2 : ℝ) • (b.priceGraph s).degree =
      PricedState.degree b.G b.is b.ls b.owner b.t s := by
  funext i
  rw [PricedState.degree,Ground.row_total,Pi.smul_apply,smul_eq_mul,GraphAlgorithms.Graph.degree]
  simp only [priceGraph,prices]
  ring

end Numerical.Board
end UniformCut.RAM
