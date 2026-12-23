import Applications.Discrepancy.Signing.Theory.Compact
import Applications.Discrepancy.Analysis.Theory.Disk

/-! Separating the bounds on the complex disk from real feasibility. -/
namespace MatrixDiscrepancy
open Matrix Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ}

structure Small (b : ℝ) (x r : ι → ℝ) (M : Matrix δ δ ℂ)
    (y s : ι → ℂ → ℂ) (D : ℂ → Matrix δ δ ℂ) : Prop where
  holD : DifferentiableOn ℂ D (closedBall 0 (1 / b^9))
  holy : ∀ i, DifferentiableOn ℂ (y i) (closedBall 0 (1 / b^9))
  hols : ∀ i, DifferentiableOn ℂ (s i) (closedBall 0 (1 / b^9))
  D0 : D 0 = 0
  y0 : ∀ i, y i 0 = (x i : ℂ)
  s0 : ∀ i, s i 0 = (r i : ℂ)
  dD : ∀ z ∈ closedBall (0 : ℂ) (1 / b^9), ‖D z‖ ≤ b^2 * (1 / b^9)
  dy : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / b^9), ‖y i z - y i 0‖ ≤ 2 * (1 / b^9)
  ds : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (1 / b^9), ‖s i z - s i 0‖ ≤ 2 * (1 / b^9)
  realy : ∀ i (t : ℝ), ((y i t).re : ℂ) = y i t
  reals : ∀ i (t : ℝ), ((s i t).re : ℂ) = s i t
  herm : ∀ t : ℝ, (M + D t).IsHermitian

structure Controlled (A : ∀ i, SpectralCap (B i) p) (b : ℝ) (M : Matrix δ δ ℂ)
    (y s : ι → ℂ → ℂ) (D : ℂ → Matrix δ δ ℂ) (f : ℂ → ℂ) : Prop where
  disk : DiskModel b f
  pd : ∀ t : ℝ, |t| ≤ 1 / b^9 → (M + D t).PosDef
  pos : ∀ t : ℝ, |t| ≤ 1 / b^9 → ∀ i, 0 < (s i t).re
  slack : ∀ t : ℝ, |t| ≤ 1 / b^9 → ∀ i, 0 < gap (A i) (y i t).re (s i t).re (M + D t)
  eq : ∀ t : ℝ, |t| ≤ 1 / b^9 → realPath f t =
    value A (fun i => (y i t).re) (fun i => (s i t).re) (M + D t)
end MatrixDiscrepancy
