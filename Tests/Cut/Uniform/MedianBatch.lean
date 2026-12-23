import Applications.Cut.Uniform.Game.MedianBatch

namespace UniformCut.Metered
open MatrixAlgorithms Tournament Work
noncomputable section

example : medianTime 0 0 + 1 = 16 := by decide

example (a b : ℝ) (le : a ≤ b) : middle [a,a,b,b] = b :=
  middle_pair_pair a b le

end
end UniformCut.Metered
