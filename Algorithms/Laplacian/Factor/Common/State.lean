import Algorithms.Laplacian.Factor.Common.Sample
import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Law

/-! The row invariant and the digit-width requirements of a single elimination step. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M n q pc H B u c : ℕ} {x : Arena (n+1) M} {s : D} {src : Source}
    {a : Store (n+1)} {L : Bag (n+1)} {dead V : Finset (Fin (n+1))}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

abbrev State (src : Source) (x : Arena (n+1) M) := StateWith (q := q) x (ReadyRadix src x)

structure Space (s : Source) (N M : ℕ) (δ : ℝ) : Prop where
  rows : ∀ d ≤ M, Quantile.Machine.Bucket.Online.Range s d δ
  size : 2*N ≤ 2^s.bits
  uniform : ∀ d ≤ N, (d:ℝ)/(↑(2^s.bits:ℕ):ℝ) ≤ δ

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
