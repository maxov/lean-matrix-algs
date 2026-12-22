import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Matrix.Mul

/-! Rectangular matrix-vector inputs. The separate column dimension
preserves the shape of a matrix with zero rows. -/
namespace MatrixAlgorithms.Dense
noncomputable section

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℝ
  x : Vec n

def rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) := List.ofFn fun i => List.ofFn (A i)

def pack (a : Input) := (List.ofFn a.x, rows a.A)

theorem pack_injective : Function.Injective pack := by
  rintro ⟨m,n,A,x⟩ ⟨r,c,B,y⟩ h
  obtain ⟨hx, ha⟩ := Prod.mk.inj h
  have hn : n = c := by simpa using congrArg List.length hx
  have hm : m = r := by simpa [rows] using congrArg List.length ha
  subst r c
  dsimp only [rows] at hx ha
  have hab : A = B := Matrix.ext fun i j => congrFun (List.ofFn_injective
    (congrFun (List.ofFn_injective ha) i)) j
  rw [hab, List.ofFn_injective hx]

def result (a : Input) := List.ofFn (a.A.mulVec a.x)

/-- The list returned by the row-wise matrix-vector program. -/
abbrev mulVec := result

theorem mulVec_eq (a : Input) : mulVec a = List.ofFn (fun i => dotProduct (a.A i) a.x) := rfl

end
end MatrixAlgorithms.Dense
