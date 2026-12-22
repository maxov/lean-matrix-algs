import RAMLib.Randomized.Contract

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
