import Algorithms.Matrix.DotProduct.Streaming.TapeDot
import Algorithms.Matrix.Rational.Dot

/-! The same signed dot over the two length-prefixed field vectors
and the variable-width stream, including the empty vector. -/
namespace BitComplexity.Bit
open Turing Stack
noncomputable section

open MatrixAlgorithms Cslib.GenericRAM RAMLib.Algebraic.Rational

variable {n b w : ℕ} {x y : Fin n → ℤ}

def input (x y : Fin n → ℤ) : Vector.PairInput ℚ := ⟨n,fun i => x i,fun i => y i⟩

theorem rational_dot (x y : Fin n → ℤ) (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    ∃ j, ExecutesSlice w ((Vector.dotProgram.program 0).map lower)
      (.initList (.inl 0) ((Vector.pairEnc ℚ).encode (input x y)))
      [.inr (IntegerDot.dot x y : ℚ)] j ∧ j ≤ 9*n+11 := by
  have h := MatrixAlgorithms.Rational.dot_time (input x y) hw
  rw [show MatrixAlgorithms.Rational.dot (input x y) = (IntegerDot.dot x y : ℚ) by
    simp [MatrixAlgorithms.Rational.dot,dotProduct,IntegerDot.dot,input]] at h
  exact h

theorem sameDot (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b)
    (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    ∃ u v k j, Computes (stream (pairs x y)) u v k ∧ k ≤ 146*scale n b ∧
      ExecutesSlice w ((Vector.dotProgram.program 0).map lower)
        (.initList (.inl 0) ((Vector.pairEnc ℚ).encode (input x y)))
        [.inr (answer u v : ℚ)] j ∧ j ≤ 9*n+11 ∧ answer u v = IntegerDot.dot x y := by
  obtain ⟨u,v,k,le,run,out⟩ := tapeDot hx hy
  obtain ⟨j,exec,time⟩ := rational_dot x y hw
  exact ⟨u,v,k,j,run,le,by rwa [out],time,out⟩

end
end BitComplexity.Bit
