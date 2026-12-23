import Applications.Cut.Nonuniform.Rounding.Theory.Tape

/-! A computable rational accuracy requirement for an additive SDP solver. -/
namespace SC
open Finset
variable {V : Type} [Fintype V]

def floorCapacity (C : V → V → ℚ) : ℚ :=
  let A := (univ.image (fun p : V × V => C p.1 p.2)).filter (0 < ·)
  (insert 1 A).min' (insert_nonempty _ _)

def tolerance (C D : V → V → ℚ) : ℚ := floorCapacity C / (∑ x, ∑ y, D x y)

theorem floorCapacity_spec (C : V → V → ℚ) :
    0 < floorCapacity C ∧ ∀ i j, 0 < C i j → floorCapacity C ≤ C i j := by
  let A := (univ.image (fun p : V × V => C p.1 p.2)).filter (0 < ·)
  have h : (insert 1 A).Nonempty := insert_nonempty _ _
  constructor
  · rcases mem_insert.mp ((insert 1 A).min'_mem h) with he|hm
    · unfold floorCapacity
      change 0 < (insert 1 A).min' h
      rw [he]; norm_num
    · exact (mem_filter.mp hm).2
  · intro i j hp
    exact (insert 1 A).min'_le _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩,hp⟩))

variable {C D : V → V → ℚ}

theorem tolerance_pos (C : V → V → ℚ) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) : 0 < tolerance C D := by
  obtain ⟨x,y,_,hp⟩ := hD
  exact div_pos (floorCapacity_spec C).1 (sum_pos'
    (fun a _ => sum_nonneg fun j _ => hw a j)
    ⟨x, mem_univ _, sum_pos' (fun j _ => hw x j) ⟨y,mem_univ _,hp⟩⟩)

theorem tolerance_le [DecidableEq V] (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y)
    (hz : ¬ ∃ S : Finset V, 0 < cost (realWeights D) (cut S) ∧ cost (realWeights C) (cut S) = 0) :
    (tolerance C D : ℝ) ≤ sdpValue (realWeights C) (realWeights D) := by
  obtain ⟨hp, hm⟩ := floorCapacity_spec C
  have h := (zero_or_lower _ _ (realWeights_nonneg hc) (realWeights_nonneg hw)
    (positive_real_demand hD) (floorCapacity C) (Rat.cast_pos.mpr hp)
    (fun i j h => Rat.cast_le.mpr (hm i j (Rat.cast_pos.mp h)))).resolve_left hz
  simpa only [cost, realWeights, mul_one, tolerance, Rat.cast_div, Rat.cast_sum] using h

/-- The solver must return a matrix with exact feasibility. The required error
is an explicit positive rational number determined by the instance alone. -/
def SolverPoint (C D Q : V → V → ℚ) : Prop :=
  Ready D Q ∧ (gramCost C Q : ℝ) ≤ sdpValue (realWeights C) (realWeights D) + tolerance C D

theorem solver_point_exists [LinearOrder V] (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) : ∃ Q, SolverPoint C D Q := by
  obtain ⟨Q,hQ,hb⟩ := rational_near_optimal hc hw hD
    (lt_add_of_pos_right _ (Rat.cast_pos.mpr (tolerance_pos C hw hD)))
  exact ⟨Q,hQ,hb.le⟩

end SC
