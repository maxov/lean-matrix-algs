import Applications.Cut.Nonuniform.Relaxation.Theory.Gap
import Applications.Cut.Nonuniform.Relaxation.Theory.Gram

/-! Identify the relaxation with the usual Gram-matrix formulation. -/
noncomputable section
open Finset
namespace SC

variable {V : Type} [Fintype V]

def gramMetric (Q : V → V → ℝ) (x y : V) := Q x x + Q y y - 2 * Q x y

/-- Symmetry, positive semidefiniteness, demand normalization and the linear
triangle constraints are the only conditions on the matrix. -/
def matrixFeasible (D Q : V → V → ℝ) : Prop :=
  (Matrix.of Q).PosSemidef ∧
  cost D (gramMetric Q) = 1 ∧
  ∀ x y z, gramMetric Q x z ≤ gramMetric Q x y + gramMetric Q y z

theorem feasible_iff_gram (D d : V → V → ℝ) :
    Feasible D d ↔ ∃ Q, matrixFeasible D Q ∧ gramMetric Q = d := by
  constructor
  · rintro ⟨hd, he, _, v, hv⟩
    obtain ⟨Q, hs, hp, hg⟩ := vectors_psd v
    have hm : gramMetric Q = d := funext fun x => funext fun y => (hg x y).symm.trans (hv x y)
    refine ⟨Q, ⟨(posSemidef_iff Q).mpr ⟨hs, hp⟩, ?_, ?_⟩, hm⟩
    · rwa [hm]
    · rw [hm]; exact hd.tri
  · rintro ⟨Q, ⟨hQ, he, ht⟩, rfl⟩
    obtain ⟨hs, hp⟩ := (posSemidef_iff Q).mp hQ
    obtain ⟨k, v, -, hv⟩ := real_distances Q hs hp
    exact ⟨Valid.of_energy v hv ht, he, k, v, hv⟩

theorem sdp_as_matrices (C D : V → V → ℝ) :
    sdpValue C D = sInf ((fun Q => cost C (gramMetric Q)) '' {Q | matrixFeasible D Q}) := by
  unfold sdpValue
  congr 1
  ext a
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := (feasible_iff_gram D d).mp hd
    exact ⟨Q, hQ, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨gramMetric Q, (feasible_iff_gram D _).mpr ⟨Q,hQ,rfl⟩, rfl⟩

end SC
