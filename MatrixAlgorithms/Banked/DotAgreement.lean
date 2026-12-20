import MatrixAlgorithms.Banked.Vector
import RealRAM.Layouts
import RealRAM.BitTape

namespace RealRAM.Bit
open Rational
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

/-- Different machines and prices, with equal outputs even on empty inputs. -/
theorem sameDot (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b)
    (s : State) (h : (pairLayout 1 2 (by decide)).holds (input x y) (cast s)) :
    let r := execute (inner 1 2 4 false) emptyEnv s
    ∃ u v k, k ≤ 146*scale n b ∧
      Execution (.ready (stream (pairs x y)) [] []) (.halt u v) k ∧
      r.value.scalar 4 0 = (answer u v : ℚ) ∧ r.usage.steps ≤ 3 + (3 + n * 12) := by
  obtain ⟨u,v,k,bound,path,out⟩ := tapeDot hx hy
  exact ⟨u,v,k,bound,path,out.symm ▸ (rational_dot s h).1,(rational_dot s h).2⟩

end
end RealRAM.Bit
