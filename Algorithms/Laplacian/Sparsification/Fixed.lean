import Algorithms.Laplacian.Sparsification.Metered

/-! Specialize the shared graph compiler to the sparsification program.
Its output graph is in shared memory, so the compiled exit projects to
the same answer. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open RAMLib.Parameters (time width)
variable {n m i r w : ℕ} {ε W : ℝ}

abbrev Driver := Resistance.Request.Driver

/-- A bound for every execution prefix, independent of the time limit. -/
def Budget (code : Flat.Program r) (w : ℕ) (xs : Cells) (N : ℕ) :=
  ∀ two : 2^1 < 2^w, QueryLimit (step (Source.coin w two) code)
    (0,initialState r xs) N

export Resistance.Request (execute)

def Correct (code : Flat.Program r) (w T : ℕ) (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  Resistance.Request.Checked code w T G K Y (Answer G (draws n m K Y) w ε) (7/K)

end GraphAlgorithms.Graph.Sparsification.Machine
