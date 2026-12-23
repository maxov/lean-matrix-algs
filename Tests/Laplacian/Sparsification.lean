import Algorithms.Laplacian.Sparsification.Theory.Grid
import Mathlib.Tactic.FinCases

/-! Sampling with replacement, missing scores and end-to-end failure budgets. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Checks
open MatrixAlgorithms Resistance GraphAlgorithms.Elim

private def pair : Graph 2 3 :=
  ⟨![0,1,1],![1,0,1],![1,1,0],fun i => by fin_cases i <;> norm_num⟩

private def potentials : Fin 1 → Vec 2 := fun _ => ![0,1]

example : mass pair potentials 0 = 1/2 ∧ mass pair potentials 1 = 1/2 ∧
    mass pair potentials 2 = 0 := by
  norm_num [mass, score, estimate, pair, potentials, Fin.sum_univ_three]

/-- Both draws pick the reversed copy. The two records together still
give the right energy on every vector. -/
example : pair.Sparsifies (sample pair _ (mass_nn pair potentials) ![1,1]) 2 0 := by
  refine sparsifies_of_exact _ (fun x => ?_) le_rfl le_rfl
  rw [energy_eq, energy_eq]
  norm_num [sample, gather, mass, score, estimate, pair, potentials,
    Fin.sum_univ_two, Fin.sum_univ_three]
  ring

example : failure pair (0 : Fin 2 → Vec 2) 3 (1/4) = 1 := by
  simp [failure, score, estimate]

variable {n m : ℕ} {G : Graph n m}

example (h : G.PositiveConnected) (hn : 1 < n) : risk G 300 4 (1/4) ≤ 1/100 := by
  refine (sparsify h hn (by decide) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

example (h : G.PositiveConnected) :
    Elim.run (active n) (lapStart G.inUnits _ (logCopies_pos n 200))
      (Resistance.failure h 200 4 (1/4)) ≤ 1/100 := by
  refine (estimate_all h (by decide) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

example (h : G.PositiveConnected) (hn : 1 < n) : gridRisk G 400 4 (1/4) ≤ 1/100 := by
  refine (sparsify_grid h hn (by decide) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

example (h : G.PositiveConnected) (hn : 1 < n) :
    Accelerated.bounded G.inUnits 700 (gridTrial G 700 4 (1/4)) ≤ 1/100 := by
  refine (sparsify_bits h hn (by decide) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

example (h : G.PositiveConnected) :
    Accelerated.bounded G.inUnits 500 (Resistance.failure h 500 4 (1/4)) ≤ 1/100 := by
  refine (estimate_bits h (by decide) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

end GraphAlgorithms.Graph.Sparsification.Checks
