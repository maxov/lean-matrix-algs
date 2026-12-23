import Algorithms.Solvers.Chebyshev.Theory.Factor

/-! Test executable iteration and its spectral contract. -/
namespace Tests.Chebyshev
open MatrixAlgorithms MatrixAlgorithms.Chebyshev

-- The preconditioned matrix is diag(1,3), and the solution is [1,1].
private def a := Chebyshev.Rational.product (!![2, 0; 0, 3])
private def b := Chebyshev.Rational.product (!![1 / 2, 0; 0, 1])

#guard solve a b #v[2, 3] #v[4, 7] (1 : ℚ) 3 0 == #v[4, 7]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 1 == #v[1 / 2, 3 / 2]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 2 == #v[6 / 7, 6 / 7]
#guard solve a b #v[2, 3] #v[0, 0] (1 : ℚ) 3 3 == #v[25 / 26, 27 / 26]
#guard solveWith (fun y u => (a y, u + (1, 0))) (fun y u => (b y, u + (0, 1)))
  #v[2, 3] #v[0, 0] (1 : ℚ) 3 2 (0 : ℕ × ℕ) == (#v[6 / 7, 6 / 7], (2, 2))

-- Zero width and nontrivial kernel. The null coordinate remains unchanged.
#guard solve (Chebyshev.Rational.product (!![2, 0; 0, 0])) b #v[2, 0] #v[4, 7] (1 : ℚ) 1 5 ==
  #v[1, 7]

example {n : ℕ} (x : Vector ℚ n) (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ) :
    Chebyshev.Rational.embed
      (solve (Chebyshev.Rational.product A) (Chebyshev.Rational.product B)
        x x (1 : ℚ) 3 k) =
      solve (A.map (Rat.castHom ℝ)).mulVecLin (B.map (Rat.castHom ℝ)).mulVecLin
        (Chebyshev.Rational.embed x) (Chebyshev.Rational.embed x) (1 : ℝ) 3 k := by
  simpa using Chebyshev.Rational.solve_embed (Chebyshev.Rational.product_embed A)
    (Chebyshev.Rational.product_embed B) x x 1 3 k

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

end Tests.Chebyshev
