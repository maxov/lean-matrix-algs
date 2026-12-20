import UniformCut.SparseSolve
import GraphAlgorithms.ElectricalPath

/-! Two query paths with different assumptions, including actual RAM budgets. -/
namespace UniformCut.SparseChecks
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor Matrix

/-- With shift two the four-vertex path needs no supplied factor.
The caller supplies only d, b, the weighted graph and the precision. -/
theorem standalone_path (rhs : Vec 4) :
    Hoare standalone (fun s => Input GraphAlgorithms.Electrical.path (fun _ => 2) rhs s ∧ s.nat 0 2 = 3)
      (RAM.approximateOutput GraphAlgorithms.Electrical.path (fun _ => 2) rhs (1/8)) 3849 := by
  have box : SDD.Bounds (fun _ : Fin 4 => 2) GraphAlgorithms.Electrical.path.weight 2 2 1 :=
    ⟨by norm_num, by norm_num, by norm_num, fun _ => ⟨le_rfl, le_rfl⟩,
      fun i => ⟨GraphAlgorithms.Electrical.path.nonneg i, le_rfl⟩⟩
  have dom : ∀ i, GraphAlgorithms.Electrical.path.degree i ≤ 2 := by
    intro i
    simp only [RealRAM.Graph.degree, Pi.add_apply, RealRAM.Graph.gather, Fin.sum_univ_three]
    fin_cases i <;> simp (config := { decide := true }) [GraphAlgorithms.Electrical.path] <;> norm_num
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  exact RAM.dominant_solve _ box dom rhs 3

def chain : RealRAM.Graph 3 2 := ⟨![0,1], ![1,2], fun _ => 1, fun _ => zero_le_one⟩

theorem needs_other_factor : ¬∀ i, chain.degree i ≤ (1:ℝ) := by
  intro h
  have := h 1
  simp only [RealRAM.Graph.degree, Pi.add_apply, RealRAM.Graph.gather, Fin.sum_univ_two] at this
  simp (config := { decide := true }) [chain] at this
  norm_num at this

/-- Exact elimination of the first two vertices of the chain with unit
shift. The second edit reads the result of the first. -/
def factor : Factor 3 :=
  ⟨[⟨1,0,1/2,by decide⟩, ⟨2,1,2/5,by decide⟩], ![2,5/2,8/5],
    by intro i; fin_cases i <;> norm_num⟩

theorem exact_factor (x : Vec 3) :
    quad (system chain 1) (MatrixAlgorithms.SparseFactor.run (transposed factor.ops) x) = diagEnergy factor.pivot x := by
  rw [system_energy, RealRAM.Graph.energy_eq]
  simp (config := { decide := true }) [diagEnergy, chain, factor, MatrixAlgorithms.SparseFactor.run, transposed, Edit.swap,
    Edit.apply, Fin.sum_univ_three, Fin.sum_univ_two, Pi.single_apply,
    show (![2,5/2,8/5] : Vec 3) 2 = 8/5 by rfl]
  ring

theorem chain_good : Good factor (system chain 1) := by
  intro x
  rw [exact_factor]
  have h : 0 ≤ diagEnergy factor.pivot x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (factor.pos i).le (sq_nonneg _)
  exact ⟨le_rfl, by linarith⟩

theorem supplied_chain (rhs : Vec 3) :
    Hoare program (fun s => Input chain 1 rhs s ∧ Stored factor s ∧ s.nat 0 2 = 3)
      (fun t => Stored factor t ∧ RAM.approximateOutput chain 1 rhs (1/8) t) 3935 := by
  have box : SDD.Bounds (1 : Vec 3) chain.weight 1 1 1 :=
    ⟨one_pos, one_pos, zero_le_one, fun _ => ⟨le_rfl, le_rfl⟩,
      fun i => ⟨chain.nonneg i, le_rfl⟩⟩
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  exact RAM.sparse_query _ box rhs factor chain_good 3

end
end UniformCut.SparseChecks
