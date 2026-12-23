import Applications.Cut.Uniform.Solver.Exact
import Applications.Cut.Uniform.Examples.Theory.Chain
import Algorithms.Graph.Examples.Theory.Path
import Algorithms.Laplacian.Schur.Theory.Clique
import Algorithms.Laplacian.Schur.Theory.Graph

/-! Regression checks from the input edge list, with no stored factor. -/
namespace UniformCut.ExactChecks
noncomputable section
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Matrix
open SparseChecks (chain)
open RAM.Exact
variable {w : ℕ}

/-- Removing the middle vertex turns the two unit edges into one edge
of conductance one half. -/
theorem middle_fill : weight (schur chain.lap 1) 0 2 = 1/2 := by
  rw [fill _ (by decide) (by decide) (by decide), chain.lap_eq]
  simp only [weight, Matrix.sub_apply, diagonal_apply, GraphAlgorithms.Graph.degree, Pi.add_apply,
    GraphAlgorithms.Graph.gather, GraphAlgorithms.Graph.adjacency, of_apply, Fin.sum_univ_two]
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
theorem automatic_chain (b : Vec 3) (hw : Cslib.WordRAM.logWidth 9 29 ≤ w) :
    ∃ y, Returns chain 1 b w y 1753 ∧ RAM.Correct chain 1 b y :=
  sdd_solve chain 1 b (fun _ => one_pos) hw

open GraphAlgorithms.Electrical

theorem path_voltage (hw : Cslib.WordRAM.logWidth 9 67 ≤ w) :
    Returns path 1 (Cut.indicator left) w pathVoltage 3291 := by
  obtain ⟨y,run,sol⟩ := solve path 1 (Cut.indicator left) (fun _ => one_pos) hw
  have eq : system path 1 = 1 + path.lap := by
    ext i j
    simp [system,Matrix.one_apply]
  rw [eq] at sol
  rwa [← Electrical.path_voltage, ← Electrical.unique _ sol]

def disconnected : GraphAlgorithms.Graph 3 1 :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => zero_le_one⟩

/-- The isolated vertex and the last vertex of the edge both give zero pivots. -/
theorem singular (hw : Cslib.WordRAM.logWidth 9 28 ≤ w) :
    ∃ y, Returns disconnected 0 ![1,-1,0] w y 1691 ∧ disconnected.lap *ᵥ y = ![1,-1,0] := by
  apply lap_solve _ _ _ hw
  refine ⟨![1,0,0],?_⟩
  rw [disconnected.lap_apply, disconnected.transpose_apply]
  ext i
  fin_cases i <;> simp (config := {decide := true}) [GraphAlgorithms.Graph.gather,
    GraphAlgorithms.Graph.flux,disconnected]

theorem empty (G : GraphAlgorithms.Graph 0 0) (d b : Vec 0) (hw : Cslib.WordRAM.logWidth 9 0 ≤ w) :
    ∃ y, Returns G d b w y 117 ∧ RAM.Correct G d b y :=
  sdd_solve G d b (fun i => Fin.elim0 i) hw

end
end UniformCut.ExactChecks
