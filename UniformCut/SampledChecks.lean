import UniformCut.SampledSolve
import GraphAlgorithms.Banked.IncidenceMeasured

/-! A complete solve without a spectral promise or a preloaded factor. -/
namespace UniformCut.SampledChecks
noncomputable section
open RealRAM GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur

variable (G : RealRAM.Graph 1 0)

theorem pos : ∀ i : Fin 1, 0 < (1 : Vec 1) i := fun _ => one_pos

theorem first_pivot (w : Incidence.Supply 2 1) :
    (Incidence.outcome G 1 pos (by decide : 0 < 1) w).diag (Fin.succ 0) = 1 := by
  let A := grounded G 1 (fun i => (pos i).le)
  let a := GraphAlgorithms.Elim.setup G 1 pos 1 (by decide)
  have eq : a.mat = A.lap := by
    simp only [a,A,GraphAlgorithms.Elim.setup,Store.mat,system,initial,split_lap]
    rw [show Matrix.diagonal (0 : Vec 2) = 0 by ext; simp [Matrix.diagonal_apply],zero_add]
  have val : a.pivot (Fin.succ 0) = 1 := by
    rw [Store.pivot_eq,eq]
    change restrict A.lap 0 0 = 1
    rw [restrict_grounded]
    simp [system,RealRAM.Graph.lap]
  rw [Incidence.outcome,Incidence.unroll,Incidence.tail,Incidence.follow]
  have only : ∀ i : Fin (0+1), i = (0 : Fin 1) := by decide
  simp only [Store.step,only,Function.update_self]
  exact val

theorem singleton (w : Incidence.Supply 2 1) (b : Vec 1) :
    Hoare (Incidence.builder ;; program) (Incidence.Source G 1 b 3 1 w)
      (RAM.approximateOutput G 1 b (1/8)) 1502 := by
  let box : SDD.Bounds (1 : Vec 1) G.weight 1 1 1 :=
    ⟨one_pos,one_pos,zero_le_one,fun _ => ⟨le_rfl,le_rfl⟩,fun i => Fin.elim0 i⟩
  let F : Factor 1 := ⟨[],fun _ => 2,fun _ => by norm_num⟩
  have good : Good F (system G 1) := by
    intro x
    simp [F,transposed,MatrixAlgorithms.SparseFactor.run,system_energy,diagEnergy,RealRAM.Graph.energy_eq]
    constructor <;> nlinarith [sq_nonneg (x 0)]
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  apply RAM.sampled_on_banks G box b Incidence.builder _ 697 0 3
  intro s h
  obtain ⟨path,inp,prec,out,c⟩ := Incidence.builder_spec pos (by decide) h
  let z := Incidence.outcome G 1 pos (by decide : 0 < 1) w
  have ops (l : List (Edit 1)) : l = [] := by
    cases l with
    | nil => rfl
    | cons e _ => exact (e.distinct (Subsingleton.elim _ _)).elim
  obtain ⟨l,tab,_,_⟩ := out.ops
  rw [ops l] at tab
  have stored : Stored F (RealRAM.run Incidence.builder emptyEnv s).value := by
    refine ⟨tab.count,tab.dst,tab.src,tab.weight,fun i => ?_⟩
    rw [out.piv i (by simp),Subsingleton.elim i 0,first_pivot,mul_one]
  refine ⟨⟨inp,prec,F,stored,good,le_rfl⟩,c.trans ?_⟩
  have size : z.draws ≤ 1 := by
    unfold z
    rw [Incidence.outcome,Incidence.unroll,Incidence.tail,Incidence.follow]
    simp only [Store.step,GraphAlgorithms.Elim.setup,initial,zero_add]
    exact (List.length_filter_le _ _).trans (split_size _ _ _)
  apply (Incidence.budget_le G 1 pos (by decide : 0 < 1) path).trans
  have h₁ : Nat.clog 2 1 = 0 := by simp
  norm_num [Incidence.fixed,Incidence.initTime,poolFee,rate,h₁]
  change 365 + 332 * z.draws ≤ 697
  omega

end
end UniformCut.SampledChecks
