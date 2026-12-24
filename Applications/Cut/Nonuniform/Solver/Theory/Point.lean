import Applications.Cut.Nonuniform.Solver.Theory.Solve
import Applications.Cut.Nonuniform.Solver.Theory.Parameters
import Applications.Cut.Nonuniform.Reduction.Theory.EndToEnd

/-! Unconditional optimization from the two rational arrays. No Gram
point or coordinate bound is supplied by the user. -/
namespace SC.Solver
open Finset
variable {n : ℕ} (C D : Fin n → Fin n → ℚ)

def point := (solve C D (bound C D) (precision C D)).getD 0

/-- Even when the optimization hypotheses fail, the fallback matrix and
all points read from the symmetric parameterization are symmetric. -/
theorem point_symmetric (i j : Fin n) : point C D i j = point C D j i := by
  unfold point solve
  cases MatrixAlgorithms.SDP.System.maximize _ _ _ _ _ with
  | none => rfl
  | some z =>
    simp only [Option.map_some,Option.getD_some,normalizeGram]
    congr 1
    simp [MatrixAlgorithms.SDP.Pattern.read,gram,add_comm]

private theorem compare (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < D i j)
    (M : Fin n → Fin n → ℝ) (hf : matrixFeasible (realWeights D) M) :
    ∃ H, (Matrix.of H).PosSemidef ∧ (∀ i j, |H i j| ≤ (bound C D : ℝ)) ∧
      (∀ i j k, gramMetric H i k ≤ gramMetric H i j + gramMetric H j k) ∧
      1 ≤ cost (realWeights D) (gramMetric H) ∧
      cost (realWeights C) (gramMetric H) ≤ cost (realWeights C) (gramMetric M) + precision C D := by
  have h := ((feasible_iff_gram _ _).mpr ⟨M,hf,rfl⟩).1
  obtain ⟨p,hp⟩ := padding_spec hc hd hD
  obtain ⟨l,eq,_,le⟩ := scale_spec hc hd hD
  have hl := Rat.cast_pos (K:=ℝ) |>.mpr l
  have ha := Rat.cast_pos (K:=ℝ) |>.mpr p
  refine ⟨_,capped_psd hl ha.le hf.1,fun i j => (capped_abs hl ha.le h i j).trans ?_,
    capped_tri hl ha.le h,?_,(capped_cost hl ha.le (realWeights_nonneg hc)).trans
      (add_le_add_right ?_ _)⟩
  · exact_mod_cast le
  · apply capped_demand (T:=(scale D:ℝ)) hl ha _ (realWeights_nonneg hd) _ h hf.2.1
    · exact_mod_cast eq.le
    · intro i j pos
      unfold realWeights at pos ⊢
      exact_mod_cast scale_mul hd i j (Rat.cast_pos.mp pos)
  · simpa [mass,realWeights] using Rat.cast_le (K:=ℝ) |>.mpr hp

theorem point_spec (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < D i j) : SolverPoint C D (point C D) := by
  obtain ⟨he,eps⟩ := precision_spec hc hd hD
  have xy : ∃ i j, i ≠ j ∧ 1 ≤ scale D * D i j := by
    obtain ⟨i,j,ne,pos⟩ := hD
    exact ⟨i,j,ne,scale_mul hd i j pos⟩
  obtain ⟨Q,run,ready,best⟩ := solve_spec C D hc hd (scale_one hd)
    (scale_spec hc hd hD).2.2.1 xy he
  rw [point,run,Option.getD_some]
  refine ⟨ready,?_⟩
  rw [← sub_le_iff_le_add]
  apply le_csInf
  · exact ⟨_,_,ready.feasible,rfl⟩
  rintro _ ⟨d,hf,rfl⟩
  obtain ⟨M,hm,rfl⟩ := (feasible_iff_gram _ _).mp hf
  obtain ⟨H,p,b,t,g,le⟩ := compare C D hc hd hD M hm
  have h : 2 * (precision C D:ℝ) ≤ tolerance C D := by exact_mod_cast eps
  linarith only [le,h,best H p b t g]

theorem success (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < D i j) (t : ℕ) :
    1 - (1/2:ℝ)^t ≤ prob (fun w : Fin (67108864*t) → Fin (tapeLength (point C D)) → Bool =>
      achieves C D (2 * sdpValue (realWeights C) (realWeights D)) (run C D (point C D) w)) :=
  rounding_reduction _ _ _ hc hd hD (fun _ => point_spec C D hc hd hD) t

end SC.Solver
