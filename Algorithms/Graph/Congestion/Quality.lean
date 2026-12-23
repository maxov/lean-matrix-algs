import Algorithms.Graph.Congestion.Theory.Build

/-! Exact rational representation of the hierarchy quality bound,
for use as an arithmetic RAM literal. -/
namespace GraphAlgorithms.Congestion.Network

def qualityRat (b c : ℕ) : ℚ :=
  let d : ℚ := depth b
  let φ := 1 / (192*d)
  let cost := 2+(1+24*φ)*(5*(gameRounds b c:ℚ)/φ)
  16 * ((b+1:ℕ):ℚ)^2 * (d*cost) * (6*d)

theorem qualityRat_eq (b c : ℕ) : (qualityRat b c : ℝ) = qualityBound b c := by
  unfold qualityRat qualityBound quality alpha beta mixPrice conductance
  push_cast
  rfl

end GraphAlgorithms.Congestion.Network
