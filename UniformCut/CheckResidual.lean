import GraphAlgorithms.Banked.SparseSolve
import UniformCut.SparseSolve

/-! Deterministic verification of a candidate in bank 6. The score and flag
are overwritten, so the test also works on arbitrary initial scratch. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor Matrix
variable {n m : ℕ} {G : RealRAM.Graph n m} {d rhs y : Vec n} {τ : ℝ}

def accepts (s : Memory) : Prop := s.nat 27 0 = 1

def tooLarge : Test 0 true :=
  .below (.mul (.load 28 (.lit 0)) (.load 28 (.lit 0))) (.load 27 (.lit 0))

def flag : Extended 0 :=
  .branch tooLarge (.storeNat 27 (.lit 0) (.lit 0)) (.storeNat 27 (.lit 0) (.lit 1))

theorem flag_spec (s : Memory) :
    Hoare flag (· = s) (fun t => (∃ b, t = s.writeNat 27 0 b) ∧
      (accepts t ↔ s.scalar 27 0 ≤ s.scalar 28 0 * s.scalar 28 0)) 12 := by
  apply Hoare.branch (a := 3) (b := 3) tooLarge
  · rintro t ⟨rfl,h⟩
    change decide (t.scalar 28 0 * t.scalar 28 0 < t.scalar 27 0) = true at h
    refine ⟨⟨⟨0,rfl⟩,?_⟩, le_rfl⟩
    change accepts (t.writeNat 27 0 0) ↔ _
    simp [accepts, Memory.writeNat, not_le.mpr (of_decide_eq_true h)]
  · rintro t ⟨rfl,h⟩
    change decide (t.scalar 28 0 * t.scalar 28 0 < t.scalar 27 0) = false at h
    refine ⟨⟨⟨1,rfl⟩,?_⟩, le_rfl⟩
    change accepts (t.writeNat 27 0 1) ↔ _
    simp [accepts, Memory.writeNat, le_of_not_gt (of_decide_eq_false h)]

def checkResidual := residual ;; inner 7 7 27 true ;; flag

def checkTime (n m : ℕ) :=
  (RealRAM.Graph.lapTime n m + (3 + n*15)) + ((3 + (3 + n*12)) + 12)

theorem checkTime_eq (n m : ℕ) : checkTime n m = 30 + 32*n + 40*m := by
  unfold checkTime RealRAM.Graph.lapTime
  ring

def Pass (G : RealRAM.Graph n m) (d rhs y : Vec n) (τ : ℝ) :=
  SDD.Passes (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y τ

/-- No assumptions about the quality of the factor or the candidate. The
strict comparison rejects exactly the scores above the squared threshold. -/
theorem check_spec {s : Memory} (h : Input G d rhs s) (out : Holds 6 y s)
    (target : s.scalar 28 0 = τ) :
    Hoare checkResidual (· = s) (fun t => Input G d rhs t ∧ Holds 6 y t ∧
      (accepts t ↔ Pass G d rhs y τ)) (checkTime n m) := by
  apply (residual_spec h out).bind
  rintro u ⟨f,r⟩
  have hu := h.keep f (by decide)
  apply (inner_spec u 7 7 27 _ _ (by decide) (by decide) hu.graph.vertices r r true).bind
  rintro v ⟨g,score⟩
  apply (flag_spec v).post
  rintro _ ⟨⟨b,rfl⟩,iff⟩
  have hv : Input G d rhs v :=
    ⟨hu.graph.keep g (by decide), g.keep (by decide) hu.diag, g.keep (by decide) hu.rhs⟩
  have inp : Input G d rhs (v.writeNat 27 0 b) := by
    refine ⟨⟨?_,?_,?_,?_,hv.graph.weight⟩,hv.diag,hv.rhs⟩
    all_goals simp [Memory.writeNat, hv.graph.vertices, hv.graph.edges, hv.graph.src, hv.graph.dst]
  refine ⟨inp, g.keep (by decide) (f.keep (by decide) out), ?_⟩
  rw [iff,score,g.scalar 28 (by decide),f.scalar 28 (by decide),target]
  simp only [Pass,SDD.Passes,Spectral.dot,CutCertificate.total_finRange,
    system,mulVec_eq_applyM,dotProduct,Pi.sub_apply]

end
end UniformCut.RAM
