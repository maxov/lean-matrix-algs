import Algorithms.Graph.Congestion.Theory.Preparation
import Algorithms.Graph.Congestion.Game

/-! Standalone preparation kernels for regional boundary tables and
the global capacity table shared by pruning and operator assembly.
The streams, the compact indices and the pointwise additions are
outside these instruction counts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (A : Finset V) (P : V → V) (w : ℕ)

def scatterSteps {I : Type} (S : Finset I) (key : I → V) :=
  4*(S.image key).card + 11*S.card + 18

def degreeSteps :=
  scatterSteps (localEdges G.src A) G.src + scatterSteps (localEdges G.dst A) G.dst

def capacitySteps := G.degreeSteps univ + scatterSteps univ P

def DegreeRun :=
  Indexed.CompactRun (localEdges G.src A) G.src (G.boundaryValue P) w ∧
    Indexed.CompactRun (localEdges G.dst A) G.dst (G.boundaryValue P) w

def CapacityRun :=
  G.DegreeRun univ P w ∧ Indexed.CompactRun univ P (G.degreeTable P univ) w ∧
    (G.cutTable P).1 = fun x => G.cut (block P x)

variable {w}

omit [Fintype V] in
theorem degree_steps : G.degreeSteps A ≤ 15*G.regionSize A+36 := by
  rw [G.region_size]
  have a : ((localEdges G.src A).image G.src).card ≤ (localEdges G.src A).card := card_image_le
  have b : ((localEdges G.dst A).image G.dst).card ≤ (localEdges G.dst A).card := card_image_le
  simp only [degreeSteps,scatterSteps,localEdges] at *
  omega

theorem degree_run (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    G.DegreeRun A P w := by
  obtain ⟨lo,hi⟩ := max_le_iff.mp wide
  have size := (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi))
  have fit (S : Finset E) : 3*S.card+3 < 2^w := by have := S.card_le_univ; omega
  exact ⟨Indexed.compact_run _ _ _ lo (fit _),Indexed.compact_run _ _ _ lo (fit _)⟩

theorem capacity_run (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    G.CapacityRun P w ∧ G.capacitySteps P ≤ 15*(Fintype.card V + 2*Fintype.card E)+54 := by
  obtain ⟨lo,hi⟩ := max_le_iff.mp wide
  have size := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  refine ⟨⟨G.degree_run univ P wide,Indexed.compact_run _ _ _ lo
    (by rw [card_univ]; omega),funext (G.cutTable_eq P)⟩,?_⟩
  have h (S : Finset E) (key : E → V) : scatterSteps S key ≤ 15*Fintype.card E+18 := by
    unfold scatterSteps
    have : (S.image key).card ≤ S.card := card_image_le
    have := S.card_le_univ
    omega
  have top : scatterSteps univ P ≤ 15*Fintype.card V+18 := by
    unfold scatterSteps
    have := (univ.image P).card_le_univ
    rw [card_univ]
    omega
  unfold capacitySteps degreeSteps
  have := h (localEdges G.src univ) G.src
  have := h (localEdges G.dst univ) G.dst
  omega

theorem prepare_levels (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    (ps : List (V → V)) :
    (∀ Q ∈ levels id ps, G.CapacityRun Q w) ∧
    ((levels id ps).map G.capacitySteps).sum ≤
      (ps.length+1)*(15*(Fintype.card V + 2*Fintype.card E)+54) := by
  refine ⟨fun Q _ => (G.capacity_run Q wide).1,?_⟩
  rw [← levels_length id ps]
  generalize levels id ps = qs
  induction qs with
  | nil => simp
  | cons Q qs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (G.capacity_run Q wide).2

end GraphAlgorithms.Congestion.Network
