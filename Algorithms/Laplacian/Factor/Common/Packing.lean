import Algorithms.Laplacian.Factor.Common.State
import Algorithms.Laplacian.Variants.Tickets.Radix.Build

/-! Fixed initialization and packing charges shared by both builders. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Refinement (Problem cache)
open Radix (layout)
noncomputable section

variable {r pc H B u c : ℕ} {s : D} {a : Problem} {src : Online.Source}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def fixed (s : Online.Source) (n m r : ℕ) :=
  initTime n m r + 11 + 38*((m+n)*r) + n*(Tally.unitTime s+94) + 2 + 7*n + 57

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
