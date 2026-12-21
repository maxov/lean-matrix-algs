import AlgorithmMath.Graph.Core.Basic

/-! Uniform sparsest cut uses the size of the smaller side. Each entry
of the undirected edge list contributes at most once, in either orientation. -/
namespace GraphAlgorithms.Cut
open MatrixAlgorithms (Vec)
open Finset
noncomputable section
variable {n m : ℕ} (G : Graph n m) (S : Finset (Fin n))

def indicator : Vec n := fun i => if i ∈ S then 1 else 0

def capacity : ℝ :=
  ∑ e, if (G.src e ∈ S ↔ G.dst e ∈ S) then 0 else G.weight e

def balance : ℕ := min S.card (n - S.card)

def expansion : ℝ := capacity G S / (balance S : ℝ)

def Valid : Prop := 0 < S.card ∧ S.card < n

theorem sum_indicator : (∑ i, indicator S i) = (S.card : ℝ) := by
  simp [indicator]

theorem energy_eq_capacity : G.energy (indicator S) = capacity G S := by
  rw [Graph.energy_eq]
  apply sum_congr rfl
  intro e _
  by_cases a : G.src e ∈ S <;> by_cases b : G.dst e ∈ S <;> simp [indicator, a, b]

theorem capacity_nonneg : 0 ≤ capacity G S := by
  rw [← energy_eq_capacity]
  exact G.energy_nonneg _

theorem balance_pos : 0 < balance S ↔ Valid S := by
  simp [Valid, balance]

@[simp] theorem capacity_compl : capacity G Sᶜ = capacity G S := by
  unfold capacity
  apply sum_congr rfl
  intro e _
  by_cases a : G.src e ∈ S <;> by_cases b : G.dst e ∈ S <;> simp [a,b]

@[simp] theorem balance_compl : balance Sᶜ = balance S := by
  have h : S.card ≤ n := by simpa using S.card_le_univ
  simp [balance, Finset.card_compl, Nat.sub_sub_self h, min_comm]

@[simp] theorem expansion_compl : expansion G Sᶜ = expansion G S := by
  simp [expansion]

structure Score where
  boundary : ℝ
  size : ℕ
  ratio : ℝ

def score (G : Graph n m) (S : Finset (Fin n)) : Score :=
  ⟨capacity G S, balance S, expansion G S⟩

/-- A proper side ensures a strictly positive balance. -/
structure Instance where
  n : ℕ
  m : ℕ
  graph : Graph n m
  side : Finset (Fin n)
  valid : Valid side

end
end GraphAlgorithms.Cut
