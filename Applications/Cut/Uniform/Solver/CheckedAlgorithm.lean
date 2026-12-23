import Applications.Cut.Uniform.Solver.SampledTrial
import Applications.Cut.Uniform.Solver.CheckResidual

/-! The flag and returned vector form one encoded result. The residual
equivalence holds on every tape, including outside the spectral event. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Elim.Incidence

def certifies (a : Machine.Request × ℝ) (out : List ℝ × Bool) :=
  let b := a.1
  ∃ y : Vec b.n, out.1 = List.ofFn y ∧
    (out.2 = true ↔ Pass b.G b.x b.b y a.2) ∧
    ∀ {L D W}, SDD.Bounds b.x b.G.weight L D W → Accurate (system b.G b.x) b.trace →
      SDD.Approx (List.finRange b.n) (List.finRange b.m) b.G.src b.G.dst b.x b.G.weight
        b.b y ((2:ℝ)^b.bits)⁻¹

theorem checked_within : UniformSearchComputableInOLogWord Machine.targetEnc
    Refinement.checkedEnc (fun _ => True) certifies (fun a => Machine.solveSize a.1)
    Machine.workBound := by
  apply Machine.checked_work
  intro b τ _ F ok
  exact ⟨_,rfl,verdict_eq _ _ _,fun box good => accurate_answer (b := b) box good ok⟩

def Returns (b : Machine.Request) (τ : ℝ) (w j : ℕ) :=
  ∃ y, certifies (b,τ) y ∧ ExecutesSlice (M := real) w (Machine.checked.program 17)
    (.initList (.inl 0) (Machine.targetEnc.encode (b,τ))) (Refinement.checkedEnc.encode y) j

theorem verdict (b : Machine.Request) (τ : ℝ) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (Machine.solveSize b) ≤ w) :
    ∃ j, Returns b τ w j ∧ j ≤ bill b.n b.m b.r b.bits b.trace + Machine.overhead b.n b.m := by
  obtain ⟨F,j,ok,run,le⟩ := Machine.checked_execute b τ hw
  refine ⟨j,⟨_,⟨_,rfl,verdict_eq _ _ _,fun box good =>
    accurate_answer (b := b) box good ok⟩,run⟩,le.trans ?_⟩
  simp only [Machine.checkCharge,Machine.solveCharge,Machine.charge,bill,queryTime]
  omega

end
end UniformCut.RAM
