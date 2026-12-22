import AlgorithmTests.Foundations.Discrete
import AlgorithmMath.Foundations.Probability.Continuation

/-! Resolve a non-dyadic boundary with a second digit. Check the charge
for an arbitrarily long continuation even when each retry costs 64. -/
namespace RAMLib.Random.Checks
open Filter Topology
noncomputable section

theorem refine_third :
    (uniform (by decide : 0 < 3)).certify (extend (1 : Fin 4) (0 : Fin 4)) = some 0 ∧
    (uniform (by decide : 0 < 3)).certify (extend (1 : Fin 4) (3 : Fin 4)) = some 1 := by
  simp only [Partition.certified,Bin.Inside,extend_point,extend_edge]
  norm_num [uniform,point,edge]

theorem retry_price (t : ℕ) :
    mean (sample3.value (fun _ => 0) (sample3.debt 256 64 (fun _ => 0) t (d := 256))) ≤ 3 := by
  refine (sample3.debt_bound (by decide : 1 < 256) (by norm_num : (0:ℝ) ≤ 64)
    (f := fun _ => 0) (fun _ => le_rfl) t (by decide : 0 < 256)).trans ?_
  norm_num [Partition.reserve]

theorem bytes_exact :
    Tendsto (fun t : ℕ => mass (sample3.certify (R := 256^t)) (some 1)) atTop (𝓝 (1/3)) := by
  have h := sample3.digits_exact (by decide : 1 < 256) 1
  rw [sample3,weighted_width,total] at h
  exact h

end
end RAMLib.Random.Checks
