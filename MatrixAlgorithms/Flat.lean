import MatrixAlgorithms.Types
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Row-major enumeration of rectangular matrices. -/
namespace MatrixAlgorithms.Dense
open Matrix
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {m n k : ℕ}

def flat (A : Mat m n) : Vec (m*n) := fun l => A l.divNat l.modNat

theorem flat_apply (A : Mat m n) (i : Fin m) (j : Fin n) :
    flat A (finProdFinEquiv (i,j)) = A i j := by
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem flat_injective : Function.Injective (flat (m := m) (n := n)) := by
  intro A B h
  ext i j
  rw [← flat_apply A i j, h, flat_apply]

theorem offset_lt (i : Fin m) (j : Fin n) : j.val + n*i.val < m*n :=
  (finProdFinEquiv (i,j)).isLt

structure Table where
  m : ℕ
  n : ℕ
  A : Mat m n

def transpose (a : Table) : Table := ⟨a.n,a.m,a.Aᵀ⟩

structure Pair extends Table where
  B : Mat m n

def sum (a : Pair) : Table := ⟨a.m,a.n,a.A+a.B⟩

structure Scaled extends Table where
  c : ℝ

def scale (a : Scaled) : Table := ⟨a.m,a.n,a.c • a.A⟩

structure Product extends Table where
  k : ℕ
  B : Mat n k

def mul (a : Product) : Table := ⟨a.m,a.k,a.A*a.B⟩

end
end MatrixAlgorithms.Dense
