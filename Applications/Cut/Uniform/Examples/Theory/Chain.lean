import Algorithms.Laplacian.Solve.Theory.SparseFactor

/-! A three-vertex example with a good two-edit factor and a shift below
the middle degree. -/
namespace UniformCut.SparseChecks
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor Matrix

def chain : GraphAlgorithms.Graph 3 2 := ⟨![0,1], ![1,2], fun _ => 1, fun _ => zero_le_one⟩

theorem needs_other_factor : ¬∀ i, chain.degree i ≤ (1:ℝ) := by
  intro h
  have := h 1
  simp only [GraphAlgorithms.Graph.degree, Pi.add_apply, GraphAlgorithms.Graph.gather, Fin.sum_univ_two] at this
  simp (config := { decide := true }) [chain] at this
  norm_num at this

/-- Exact elimination of the first two vertices of the chain with unit
shift. The second edit reads the result of the first. -/
def factor : Factor 3 :=
  ⟨[⟨1,0,1/2,by decide⟩, ⟨2,1,2/5,by decide⟩], ![2,5/2,8/5],
    by intro i; fin_cases i <;> norm_num⟩

theorem exact_factor (x : Vec 3) :
    quad (system chain 1) (MatrixAlgorithms.SparseFactor.run (transposed factor.ops) x) = diagEnergy factor.pivot x := by
  rw [system_energy, GraphAlgorithms.Graph.energy_eq]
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

end
end UniformCut.SparseChecks
