import Algorithms.Cut.Uniform.Trials.Probes
import Algorithms.Machine.Approximation.CDF
import Algorithms.Machine.Randomness.Sampling.Inverse.Array

/-! The two scalar decoders, including their finite ticket and grid sizes. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open RAMLib RAMLib.Approximation RAMLib.Random.Inverse
variable {n m r w : ℕ}

def radius (r : ℕ) := width r + 3
def grid (n m r : ℕ) (normal : Bool) : RAMLib.Random.Inverse.Grid :=
  ⟨54*r+3,if normal then terms (radius r ^ 2) (2*radius r) else width r+4,
    radius r,offset r,step n m r⟩

theorem normal_value (j : Word r) :
    (grid n m r true).value CDF.normal j =
      (unpack (scalar n m r (Gaussian.cdf (width r)) j):ℝ) * step n m r := by
  have eq : (grid n m r true).cumulative CDF.normal j =
      Gaussian.cdf (width r) ∘ Random.Quantized.boundary (offset r) (step n m r) := by
    funext i
    exact CDF.normal_eval (v := (grid n m r true).args j
      (Random.Quantized.boundary (offset r) (step n m r) i)) (b := width r) rfl
  rw [Random.Inverse.Grid.value,Random.Inverse.Grid.digit,eq]
  simp only [Random.Quantized.boundary,grid,scalar,unpack,offset,Int.cast_sub,Int.cast_natCast]

theorem cauchy_value (j : Word r) :
    (grid n m r false).value CDF.cauchy j =
      (unpack (scalar n m r (cauchy (width r)) j):ℝ) * step n m r := by
  have eq : (grid n m r false).cumulative CDF.cauchy j =
      cauchy (width r) ∘ Random.Quantized.boundary (offset r) (step n m r) := by
    funext i
    exact CDF.cauchy_eval (v := (grid n m r false).args j
      (Random.Quantized.boundary (offset r) (step n m r) i)) (b := width r)
  rw [Random.Inverse.Grid.value,Random.Inverse.Grid.digit,eq]
  simp only [Random.Quantized.boundary,grid,scalar,unpack,offset,Int.cast_sub,Int.cast_natCast]

theorem depth : CDF.normal.depth ≤ 11 ∧ CDF.cauchy.depth ≤ 11 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem pure : readOnly (element CDF.normal) ∧ readOnly (element CDF.cauchy) := by decide

end UniformCut.Grid.Coordinates.Decoder
