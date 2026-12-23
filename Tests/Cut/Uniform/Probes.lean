import Applications.Cut.Uniform.Reference.ProbeBudget

/-! The boundary bins include both tails, and the two kinds of probes
share a contiguous buffer. -/
noncomputable section
namespace UniformCut.Checks
open Grid.Coordinates RAMLib.Random RAMLib.Approximation

example : (Quantized.clamp (Nat.two_pow_pos 3) 2 (-100)).val = 0 := by decide
example : (Quantized.clamp (Nat.two_pow_pos 3) 2 100).val = 7 := by decide

example (x : RAMLib.Words.Buffer (count 2 1) (width 1)) :
    (layout 2 1 x).1 1 = x ⟨1,by decide⟩ ∧ (layout 2 1 x).2 0 0 = x ⟨2,by decide⟩ ∧
      (layout 2 1 x).2 71 1 = x ⟨145,by decide⟩ := ⟨rfl,rfl,rfl⟩

example (n m r : ℕ) (j : Word r) :
    (Decoder.grid n m r true).value CDF.normal j =
      (Grid.unpack (scalar n m r (Gaussian.cdf (width r)) j):ℝ) * step n m r :=
  Decoder.normal_value j

example (n m : ℕ) (hn : 2 ≤ n) :
    RAM.probeTime n m ≤ n * Work.bits n^90 := (RAM.probe_budget m hn).2.2

end UniformCut.Checks
