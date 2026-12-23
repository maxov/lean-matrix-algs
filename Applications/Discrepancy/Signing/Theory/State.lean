import Applications.Discrepancy.Curvature.Theory.Moment
import Applications.Discrepancy.Curvature.Theory.Clip
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
## A free margin

The matrix M may be smaller than the maximum allowed margin. This lets
us retain M while freezing a coordinate. A local trial changes M by the
negative of the change in the touching affine majorant of the cap.
-/
namespace MatrixDiscrepancy
noncomputable section

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι δ : Type} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ}

def compMat {D : Matrix δ δ ℂ} (a : SpectralCap D p) : Matrix δ δ ℂ := Real.sqrt 8 • a.Q

def gap {D : Matrix δ δ ℂ} (a : SpectralCap D p) (x r : ℝ) (M : Matrix δ δ ℂ) : ℝ :=
  r^2 / (4 - x^2) - 25 * (1 + moment p (compMat a) M)

structure Feas (A : ∀ i, SpectralCap (B i) p) (K : Matrix δ δ ℂ)
    (x r : ι → ℝ) (M : Matrix δ δ ℂ) : Prop where
  cube : ∀ i, |x i| ≤ 1
  pos : ∀ i, 0 < r i
  pd : M.PosDef
  margin : M + (∑ i, (A i).H (x i) (r i)) ≤ K
  slack : ∀ i, 0 < gap (A i) (x i) (r i) M

def value (A : ∀ i, SpectralCap (B i) p) (x r : ι → ℝ) (M : Matrix δ δ ℂ) : ℝ :=
  moment 1 1 M + ∑ i, (r i + (gap (A i) (x i) (r i) M)⁻¹)

def IsBest (A : ∀ i, SpectralCap (B i) p) (K : Matrix δ δ ℂ)
    (x r : ι → ℝ) (M : Matrix δ δ ℂ) : Prop :=
  ∀ y s N, Feas A K y s N → value A x r M ≤ value A y s N

def Endpoint : Prop :=
  ∀ (ι δ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype δ] [DecidableEq δ]
    (p : ℕ), 2 ≤ p → ∀ (B : ι → Matrix δ δ ℂ)
    (A : ∀ i, SpectralCap (B i) p) (K : Matrix δ δ ℂ)
    (x r : ι → ℝ) (M : Matrix δ δ ℂ), Feas A K x r M →
    ∃ y s N, Feas A K y s N ∧ ∃ i, y i = 1 ∨ y i = -1

end
end MatrixDiscrepancy
