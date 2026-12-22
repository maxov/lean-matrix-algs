import Algorithms.Machine.Randomness.Online.Weighted.Cost

/-! Three outcomes from independent three-bit words or single-bit requests.
A fixed one-word table cannot realize this probability. -/
namespace RAMLib.Online.Tests
open Filter Topology Random Flat
noncomputable section

def source (k : Words.Source) : Source := ⟨k,8,3,by decide⟩

theorem thirds (k : Words.Source) (x : Data 24) (h : Uniform.Input (source k) 3 x) :
    Tendsto (fun t => (run (step (source k) (Uniform.sample.program 8)) t (0,x)).expectReal
      (observed fun a => if a.1 = .inl 0 then 1 else 0)) atTop (𝓝 (1/3)) := by
  let f : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0
  have hf : mean f = 1/3 := by norm_num [mean,Fin.sum_univ_three,f]
  rw [← hf]
  refine (Uniform.contract h (by change Uniform.sample.size < 2^8; decide)).exact_law f _ ?_ ?_ ?_ ?_
  · intro i; unfold f; split <;> norm_num
  · intro i; unfold f; split <;> norm_num
  · norm_num [mean,Fin.sum_univ_three,f]
  · rintro i a rfl; simp [f]

end
end RAMLib.Online.Tests

namespace RAMLib.Online.Tests
open Filter Topology Flat
noncomputable section

/-- Non-dyadic probability and an empty middle bin under either source. -/
theorem weighted_third {k : Words.Source} {x : Data 24}
    (h : Weighted.Input ⟨k,16,12,by decide⟩ 0 ![2,0,1] x) :
    Tendsto (fun t => (run (step ⟨k,16,12,by decide⟩ (Weighted.code.program 8)) t (0,x)).expectReal
      (observed fun a => if a.1 = .inl 2 then 1 else 0)) atTop (𝓝 (1/3)) := by
  have room : Weighted.Room ⟨k,16,12,by decide⟩ 3 := by
    constructor
    · change 1 < 2^12; decide
    · change 6*3*(Weighted.retryCost 3+3) ≤ 2^12; decide
  have prob := Weighted.probability h room (by change Weighted.code.size < 2^16; decide) 2
  norm_num [Fin.sum_univ_three] at prob
  exact prob

end
end RAMLib.Online.Tests
