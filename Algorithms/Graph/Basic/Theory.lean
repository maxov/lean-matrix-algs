import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

namespace GraphAlgorithms
open MatrixAlgorithms (Vec)
open Matrix Finset
noncomputable section

/-- One arbitrary orientation per undirected edge. Parallel edges, loops,
isolated vertices and zero conductances are permitted. -/
structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  weight : Vec m
  nonneg : ∀ i, 0 ≤ weight i

namespace Graph
variable {n m : ℕ} (G : Graph n m)

def incidence : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if j = G.src i then 1 else 0) - (if j = G.dst i then 1 else 0)

def lap : Matrix (Fin n) (Fin n) ℝ :=
  G.incidenceᵀ * (diagonal G.weight * G.incidence)

def flux (x : Vec n) : Vec m := fun i => G.weight i * (x (G.src i) - x (G.dst i))

def energy (x : Vec n) : ℝ := dotProduct x (G.lap *ᵥ x)

def seminorm (x : Vec n) : ℝ := Real.sqrt (G.energy x)

theorem incidence_apply (x : Vec n) (i : Fin m) :
    (G.incidence *ᵥ x) i = x (G.src i) - x (G.dst i) := by
  simp [mulVec, dotProduct, incidence, sub_mul, sum_sub_distrib, ite_mul]

def gather (d : Fin m → Fin n) (w : Vec m) : Vec n :=
  fun j => ∑ i, if j = d i then w i else 0

theorem transpose_apply (x : Vec m) :
    G.incidenceᵀ *ᵥ x = gather G.src x + gather G.dst (-x) := by
  ext j
  simp only [mulVec, dotProduct, Matrix.transpose_apply, incidence, of_apply, Pi.add_apply, gather,
    Pi.neg_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem lap_apply (x : Vec n) : G.lap *ᵥ x = G.incidenceᵀ *ᵥ G.flux x := by
  rw [lap, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal, incidence_apply]
  rfl

theorem energy_eq (x : Vec n) :
    G.energy x = ∑ i, G.weight i * (x (G.src i) - x (G.dst i))^2 := by
  rw [energy, lap_apply, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [incidence_apply, flux]
  ring

theorem energy_nonneg (x : Vec n) : 0 ≤ G.energy x := by
  rw [energy_eq]
  exact sum_nonneg fun i _ => mul_nonneg (G.nonneg i) (sq_nonneg _)

theorem seminorm_sq (x : Vec n) : G.seminorm x ^ 2 = G.energy x :=
  Real.sq_sqrt (G.energy_nonneg x)

theorem lap_symm : G.lapᵀ = G.lap := by
  rw [Graph.lap, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

def degree (G : Graph n m) := gather G.src G.weight + gather G.dst G.weight

end Graph
end
end GraphAlgorithms
