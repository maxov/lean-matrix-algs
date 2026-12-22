import Algorithms.Solvers.ProjectedGradient.Work

/-! Regression proofs for the accuracy input. The two active faces are distinct.
An empty box still needs the counted setup and one iteration. -/
namespace MatrixAlgorithms.Projected
open Operator Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def sample : Problem Diag :=
  ⟨2,⟨rfl,fun _ => 1⟩,⟨![-1,0],![1,2],by intro i; fin_cases i <;> norm_num⟩,
    0,![-3,5],1,2,by norm_num,by norm_num⟩

private theorem three : sample.count = 3 := by
  change ⌈(1:ℝ)/2 * (∑ i : Fin 2, ((![1,2] i : ℝ) - ![-1,0] i)^2) / 2⌉₊ + 1 = 3
  norm_num [Fin.sum_univ_two]

private theorem clipped (x : Vec sample.n) :
    sample.box.step (diagonal.action sample.a) sample.b (1/sample.L) x = ![-1,2] := by
  have eq : diagonal.action sample.a x = x := by
    funext i
    change (Matrix.mulVec (Matrix.diagonal (fun _ : Fin 2 => (1:ℝ))) x) i = x i
    rw [Matrix.mulVec_diagonal,one_mul]
  rw [Box.step,eq,show sample.L = 1 from rfl,div_one,one_smul,add_sub_cancel]
  change (fun i : Fin 2 => min (max (![(-3:ℝ),5] i) (![-1,0] i)) (![1,2] i)) = _
  funext i
  fin_cases i <;> norm_num

example : ∃ t, ExecutesSlice (M := real) 8 ((Problem.program diagonal).program 0)
    (.initList (.inl 0) ((Problem.encoding diagonal).encode sample))
    [.inl 2,.inr (-1),.inr 2] t ∧ t ≤ 557 := by
  obtain ⟨t,run,cost⟩ := sample.run_at diagonal (w := 8) (by decide) (by decide) (by rw [three]; decide)
  have result : sample.solve diagonal = [-1,2] := by
    change List.ofFn (sample.box.iterate (diagonal.action sample.a) sample.b
      (1/sample.L) sample.x sample.count) = _
    rw [three,Box.iterate_succ,clipped]
    rfl
  have bound := sample.envelope diagonal (T := 24) (fun _ _ => le_rfl)
  rw [three] at bound
  rw [result] at run
  exact ⟨_,run,cost.trans bound⟩

private def empty : Problem Diag :=
  ⟨0,⟨rfl,![]⟩,⟨![],![],by intro i; exact Fin.elim0 i⟩,![],![],1,1,by norm_num,by norm_num⟩

example : ∃ t, ExecutesSlice (M := real) 8 ((Problem.program diagonal).program 0)
    (.initList (.inl 0) ((Problem.encoding diagonal).encode empty)) [.inl 0] t ∧ t ≤ 85 := by
  have one : empty.count = 1 := by
    change ⌈(1:ℝ)/2 * (∑ i : Fin 0, ((empty.box.upper i) - empty.box.lower i)^2) / 1⌉₊ + 1 = 1
    simp
  obtain ⟨_,run,cost⟩ := empty.run_at diagonal (w := 8) (by decide) (by decide) (by rw [one]; decide)
  have bound := empty.envelope diagonal (T := 4) (fun _ _ => le_rfl)
  rw [one] at bound
  exact ⟨_,run,cost.trans bound⟩

end
end MatrixAlgorithms.Projected
