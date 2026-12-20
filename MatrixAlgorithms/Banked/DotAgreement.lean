import MatrixAlgorithms.Banked.Clients
import RealRAM.BitTape

namespace RealRAM.Bit
open Rational
noncomputable section

variable {n b : ℕ} {x y : Fin n → ℤ}

def input (x y : Fin n → ℤ) : PairInput :=
  ⟨n,fun i => x i,fun i => y i⟩

/-- All completions of the two vectors and the header are allowed. -/
theorem rational_dot (s : State) (h : (pairLayout 1 2 (by decide)).holds (input x y) (cast s)) :
    let r := execute Clients.innerProduct.impl.program emptyEnv s
    r.value.scalar 4 0 = (IntegerDot.dot x y : ℚ) ∧ r.usage.steps ≤ Dot.budget n := by
  obtain ⟨⟨_,_,rfl,out⟩,time⟩ := Clients.innerProduct.impl.correct (input x y) _ h
  rw [← agreement] at out time
  refine ⟨?_,time⟩
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_intCast]
  change (lift (execute Clients.innerProduct.impl.program emptyEnv s)).value.scalar 4 0 = _
  exact Eq.trans out (by simp [Dot.dot,input,dotProduct,IntegerDot.dot])

/-- Different machines and prices, with equal outputs even on empty inputs. -/
theorem sameDot (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b)
    (s : State) (h : (pairLayout 1 2 (by decide)).holds (input x y) (cast s)) :
    let r := execute Clients.innerProduct.impl.program emptyEnv s
    ∃ u v k, k ≤ 146*scale n b ∧
      Execution (.ready (stream (pairs x y)) [] []) (.halt u v) k ∧
      r.value.scalar 4 0 = (answer u v : ℚ) ∧ r.usage.steps ≤ Dot.budget n := by
  obtain ⟨u,v,k,bound,path,out⟩ := tapeDot hx hy
  exact ⟨u,v,k,bound,path,out.symm ▸ (rational_dot s h).1,(rational_dot s h).2⟩

end
end RealRAM.Bit
