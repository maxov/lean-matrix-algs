import Algorithms.Laplacian.Variants.Shifted.Run
import Applications.Cut.Uniform.Solver.Sparse

/-! The mathematical predicate checked on the raw vector, before recentering. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Elim.Incidence

variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {d rhs y : Vec n} {τ : ℝ}

def Pass (G : GraphAlgorithms.Graph n m) (d rhs y : Vec n) (τ : ℝ) :=
  SDD.Passes (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y τ

theorem verdict_eq (a : Refinement.Problem) (v : Vec a.n) (τ : ℝ) :
    Refinement.verdict a v τ = true ↔ Pass a.G a.x a.b v τ := by
  rw [Refinement.verdict,decide_eq_true_iff]
  change Refinement.distance (Matrix.mulVec (system a.G a.x) v) a.b ≤ _ ↔ _
  simp only [Refinement.distance,Pass,SDD.Passes,Spectral.dot,CutCertificate.total_finRange,
    system,mulVec_eq_applyM]

theorem checkTime_eq (n m : ℕ) : Incidence.Machine.overhead n m = 66+27*n+38*m := by
  unfold Incidence.Machine.overhead Refinement.checkTime
  omega

end
end UniformCut.RAM
