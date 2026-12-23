import Algorithms.Solvers.Chebyshev.Theory.RationalStopping
import Algorithms.Solvers.Chebyshev.Theory.Recursive
import Algorithms.Solvers.Chebyshev.Theory.Factor

/-! Test executable iteration and its spectral contract. -/
namespace Tests.Chebyshev
open MatrixAlgorithms MatrixAlgorithms.Chebyshev

-- The preconditioned matrix is diag(1,3), and the solution is [1,1].
private def a := RationalVector.product (!![2, 0; 0, 3])
private def b := RationalVector.product (!![1 / 2, 0; 0, 1])

private def goal : Rational.Target := ⟨1,3,1/20,by norm_num,by norm_num,by norm_num⟩
#guard goal.count == 3
#guard goal.iterate a b #v[2, 3] #v[0, 0] == #v[25 / 26, 27 / 26]
#guard Rational.Target.count ⟨1,1,1/1000,by norm_num,by norm_num,by norm_num⟩ == 1
#guard Rational.Target.count ⟨1,3,1,by norm_num,by norm_num,by norm_num⟩ == 0

#guard solve a b #v[2, 3] #v[4, 7] (1 : ℚ) 3 0 == #v[4, 7]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 1 == #v[1 / 2, 3 / 2]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 2 == #v[6 / 7, 6 / 7]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 3 == #v[25 / 26, 27 / 26]
#guard solveWith (fun y u => (a y, u + (1, 0))) (fun y u => (b y, u + (0, 1)))
  #v[2, 3] #v[0, 0] (1 : ℚ) 3 2 (0 : ℕ × ℕ) == (#v[6 / 7, 6 / 7], (2, 2))

-- Zero width and nontrivial kernel. The null coordinate remains unchanged.
#guard solve (RationalVector.product (!![2, 0; 0, 0])) b #v[2, 0] #v[4, 7] (1 : ℚ) 1 5 ==
  #v[1, 7]

example {n : ℕ} (x : Vector ℚ n) (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ) :
    RationalVector.embed
      (solve (RationalVector.product A) (RationalVector.product B)
        x x (1 : ℚ) 3 k) =
      solve (A.map (Rat.castHom ℝ)).mulVecLin (B.map (Rat.castHom ℝ)).mulVecLin
        (RationalVector.embed x) (RationalVector.embed x) (1 : ℝ) 3 k := by
  simpa using Chebyshev.Rational.solve_embed (RationalVector.product_embed A)
    (RationalVector.product_embed B) x x 1 3 k

example {n : ℕ} {A B : Vec n →ₗ[ℝ] Vec n} {m : ℝ}
    (h : Spectrum A B m m) (x z : Vec n) :
    energy A (solve A B (A z) x m m 1 - z) = 0 := by
  have hp := h.positive
  apply le_antisymm
  · simpa [ratio, div_self hp.ne'] using h.convergence (z := z) x rfl 1
  · exact h.nonneg _

-- Nine calls to each operator suffice for sixteen bits with the same factor
-- certificate used by the Richardson solver.
open Matrix SparseFactor in
example {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {F : Factor n}
    (good : Good F A) (symm : Aᵀ = A) (z : Vec n) :
    Real.sqrt (quad A (solve A.mulVecLin (correct F) (A *ᵥ z) 0 (1 / 3 : ℝ) 1 9 - z)) ≤
      (1 / 2 : ℝ)^16 * Real.sqrt (quad A (0 - z)) :=
  good.compatible.accelerated symm 0 (z := z) rfl (by decide : 9 * (16 + 1) ≤ 17 * 9)

-- The certified inner solve is a valid outer preconditioner even for singular
-- systems. Only the direct comparison between the two matrices is needed.
example {n : ℕ} {A B C : Vec n →ₗ[ℝ] Vec n} {m M : ℝ}
    (h : Spectrum A B m M)
    (symm : ∀ x y, dotProduct (C x) y = dotProduct (C y) x)
    (comparison : ∀ x, energy A x ≤ energy C x ∧ energy C x ≤ 2 * energy A x) :
    Spectrum C (inverseAction A B m M
      (stopIndex h.positive h.ordered (by norm_num : (0:ℝ) < 1/2))) (1/2) 3 := by
  have ref := h.refined (ε := 1/2) (by norm_num) (by norm_num)
  convert ref.transfer (l := 1) (u := 2) (by norm_num) (by norm_num) symm
    (by simpa using comparison) using 1 <;> norm_num

private def inner := RationalVector.product (!![2, 0; 0, 0])
private def outer := RationalVector.product (!![3, 0; 0, 0])

#guard solveWith (fun y s => (outer y, s + (1, 0, 0)))
    (fun v s => solveWith (fun y t => (inner y, t + (0, 1, 0)))
      (fun y t => (y, t + (0, 0, 1))) v #v[0,0] (1 : ℚ) 3 1 s)
    #v[6,0] #v[0,7] (1/2 : ℚ) 3 2 (0 : ℕ × ℕ × ℕ) == (#v[192/73,7], (2,2,2))

end Tests.Chebyshev
