import UniformCut.ExactElimination
import UniformCut.SparseChecks
import GraphAlgorithms.SchurClique
import GraphAlgorithms.SchurGraph

/-! Regression checks from the input edge list, with no stored factor. -/
namespace UniformCut.ExactChecks
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Matrix
open SparseChecks (chain)

/-- Removing the middle vertex turns the two unit edges into one edge
of conductance one half. -/
theorem middle_fill : weight (schur chain.lap 1) 0 2 = 1/2 := by
  rw [fill _ (by decide) (by decide) (by decide), chain.lap_eq]
  simp only [weight, Matrix.sub_apply, diagonal_apply, RealRAM.Graph.degree, Pi.add_apply,
    RealRAM.Graph.gather, GraphAlgorithms.Graph.adjacency, of_apply, Fin.sum_univ_two]
  norm_num (config := {decide := true}) [chain]

/-- Split one of the two edges into unequal copies before sampling. -/
theorem split_chain (x : Vec 3) :
    let j : Fin 3 → Fin 3 := ![0,0,2]
    let w : Vec 3 := ![1/3,2/3,1]
    quad (schur chain.lap 1) x = quad chain.lap x - GraphAlgorithms.CliqueSample.star w (x ∘ j) (x 1) +
      (3 : ℝ) * ∑ a, ∑ b, GraphAlgorithms.CliqueSample.mass w a b * GraphAlgorithms.CliqueSample.sample w (x ∘ j) a b := by
  intro j w
  apply sampled_schur (lap_network chain) (lap_shift chain 1) j w (by decide)
  · intro e
    fin_cases e <;> norm_num [w]
  intro i
  rw [chain.lap_eq]
  fin_cases i <;> simp (config := {decide := true}) [weight, w, j,
    GraphAlgorithms.Graph.adjacency, chain, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num

/-- The unit shift fails the degree test in SparseChecks. Exact setup
constructs a factor for every right-hand side in this case too. -/
theorem automatic_chain (b : Vec 3) :
    Hoare RAM.Exact.program (Input chain 1 b) (RAM.solveOutput chain 1 b) 3891 :=
  RAM.Exact.sdd_solve chain 1 b (fun _ => one_pos)

theorem path_voltage :
    Hoare RAM.Exact.program (Input GraphAlgorithms.Electrical.path 1 (GraphAlgorithms.Cut.indicator GraphAlgorithms.Electrical.left))
      (Holds 6 GraphAlgorithms.Electrical.pathVoltage) 8044 := by
  apply (RAM.Exact.solve GraphAlgorithms.Electrical.path 1 (GraphAlgorithms.Cut.indicator GraphAlgorithms.Electrical.left)
    (fun _ => one_pos)).post
  rintro t ⟨_,y,hy,sol⟩
  have eq : system GraphAlgorithms.Electrical.path 1 = 1 + GraphAlgorithms.Electrical.path.lap := by
    ext i j
    simp [system,Matrix.one_apply]
  rw [eq] at sol
  rwa [← GraphAlgorithms.Electrical.path_voltage, ← GraphAlgorithms.Electrical.unique _ sol]

def disconnected : RealRAM.Graph 3 1 :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => zero_le_one⟩

/-- The isolated vertex and the last vertex of the edge both give zero
pivots. We only prescribe the demand, leaving the additive constants free. -/
theorem singular :
    Hoare RAM.Exact.program (Input disconnected 0 ![1,-1,0])
      (fun t => ∃ y, Holds 6 y t ∧ disconnected.lap *ᵥ y = ![1,-1,0]) 3795 := by
  apply RAM.Exact.lap_solve
  refine ⟨![1,0,0],?_⟩
  rw [disconnected.lap_apply, disconnected.transpose_apply]
  ext i
  fin_cases i <;> simp (config := {decide := true}) [RealRAM.Graph.gather,
    RealRAM.Graph.flux,disconnected]

theorem empty (G : RealRAM.Graph 0 0) (d b : Vec 0) :
    Hoare RAM.Exact.program (Input G d b) (RAM.solveOutput G d b) 48 :=
  RAM.Exact.sdd_solve G d b (fun i => Fin.elim0 i)

end
end UniformCut.ExactChecks
