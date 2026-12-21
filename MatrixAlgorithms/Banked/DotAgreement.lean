import MatrixAlgorithms.Banked.Vector
import RealRAM.Layouts
import RealRAM.RationalRAM
import BitComplexity.TapeDot

namespace RealRAM.Bit
open Rational BitComplexity
noncomputable section

variable {n b : ℕ} {x y : Fin n → ℤ}

def input (x y : Fin n → ℤ) : PairInput :=
  ⟨n,fun i => x i,fun i => y i⟩

/-- All completions of the two vectors and the header are allowed. -/
theorem rational_dot (s : State) (h : (pairLayout 1 2 (by decide)).holds (input x y) (cast s)) :
    let r := execute (inner 1 2 4 false) emptyEnv s
    r.value.scalar 4 0 = (IntegerDot.dot x y : ℚ) ∧ r.usage.steps ≤ 3 + (3 + n * 12) := by
  obtain ⟨⟨_,out⟩,time⟩ := inner_spec (cast s) 1 2 4 (input x y).x (input x y).y
    (by decide) (by decide) h.1 h.2.1 h.2.2 false _ rfl
  rw [← agreement] at out time
  refine ⟨?_,time⟩
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_intCast]
  change (lift (execute (inner 1 2 4 false) emptyEnv s)).value.scalar 4 0 = _
  exact Eq.trans out (by simp [input,dotProduct,IntegerDot.dot])

end
end RealRAM.Bit
