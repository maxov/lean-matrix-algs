import Algorithms.Laplacian.Sparsification.Theory.Augmentation

/-! Check the smallest positive vertex count, and the necessity of
sampling provenance when the input has multiple components. -/
noncomputable section
namespace Tests.Laplacian.Augmentation
open GraphAlgorithms GraphAlgorithms.Graph GraphAlgorithms.Graph.Sparsification
open GraphAlgorithms.Graph.Sparsification.Augmentation MatrixAlgorithms

-- A single draw recovers the one anchor edge. Projection zeroes its
-- weight, so the output is spectrally exact on the original vertex.
example (G : Graph 1 0) :
    G.Sparsifies (project (by decide) (sample (augment G 2)
      (fun _ => 1) (fun _ => zero_le_one) (id : Fin 1 → Fin 1))) 1 (1/2) := by
  apply project_sample _ (by norm_num) (by norm_num) (by norm_num)
  apply sparsifies_of_exact _ _ le_rfl (by norm_num)
  intro x
  simp [energy_eq,sample]

private def empty : Graph 2 0 := ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun e => Fin.elim0 e⟩

private def μ := amount empty 2
private theorem pos : 0 < μ := amount_pos empty (by decide)

private def extra : Graph 3 3 where
  src := ![0,0,1]
  dst := ![1,2,2]
  weight := ![μ,μ,μ/8]
  nonneg e := by fin_cases e <;> simp <;> linarith [pos]

-- A permitted approximation to the augmented graph can contain a tiny
-- extra edge between the two isolated old vertices. It fails after projection.
example : (augment empty 2).Sparsifies extra 3 (1/4) ∧
    ¬empty.Sparsifies (project (by decide) extra) 3 (1/2) := by
  constructor
  · refine ⟨le_rfl, fun x => ?_⟩
    have identity : (augment empty 2).energy x =
        μ * (x 0 - x 1)^2 + μ * (x 0 - x 2)^2 := by
      rw [energy_eq, Fin.sum_univ_add]
      simp only [augment,Fin.append_right,Finset.univ_eq_empty,Finset.sum_empty,
        zero_add,Fin.sum_univ_two]
      rfl
    have nn := (augment empty 2).energy_nonneg x
    rw [identity] at nn ⊢
    rw [energy_eq,Fin.sum_univ_three]
    simp [extra]
    constructor
    · linarith [mul_nonneg pos.le (sq_nonneg (x 1 - x 2))]
    nlinarith [mul_nonneg pos.le (sq_nonneg (2*x 0 - x 1 - x 2))]
  intro h
  have bound := (h.2 ![0,1]).2
  norm_num [energy_eq,Fin.sum_univ_three,project,extra,lower] at bound
  linarith [pos]

end Tests.Laplacian.Augmentation
