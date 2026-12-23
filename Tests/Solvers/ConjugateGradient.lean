import Algorithms.Solvers.ConjugateGradient.Theory.Rational

/-! Noncommuting operators, rational execution and a singular system
with a preconditioner self-adjoint only on the image of A. -/
namespace Tests.ConjugateGradient
open MatrixAlgorithms MatrixAlgorithms.ConjugateGradient MatrixAlgorithms.RationalVector

private def a := product (!![4,1;1,3])
private def b := product (!![1/4,0;0,1/3])

#guard (iterate dot a b #v[1,2] #v[0,0] 0).x == #v[0,0]
#guard (iterate dot a b #v[1,2] #v[0,0] 1).x == #v[19/92,38/69]
#guard (iterate dot a b #v[1,2] #v[0,0] 2).x == #v[1/11,7/11]
#guard (runWith dot (fun y u => (a y, u + (1, 0))) (fun y u => (b y, u + (0, 1)))
    #v[1,2] #v[0,0] 2 (0 : ℕ × ℕ)).2 == (3,2)

private def sing := product (!![2,0;0,0])
private def skew := product (!![1/2,3;5,0])

#guard (iterate dot sing skew #v[4,0] #v[0,7] 1).x == #v[2,27]
#guard (iterate dot sing skew #v[4,0] #v[0,7] 5).x == #v[2,27]
#guard (iterate dot sing skew #v[4,0] #v[2,7] 5).x == #v[2,7]

private theorem spectral : Chebyshev.Spectrum
    (!![2,0;0,0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin
    (!![1/2,3;5,0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin 1 1 := by
  refine ⟨by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro x y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro x
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  · intro x
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

example (v x : Vector ℚ 2) :
    sing (iterate dot sing skew (sing v) x 2).x = sing v := by
  have hs (u : Vector ℚ 2) :
      embed (sing u) = (!![2,0;0,0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin (embed u) := by
    rw [sing, product_embed]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hb (u : Vector ℚ 2) :
      embed (skew u) = (!![1/2,3;5,0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin (embed u) := by
    rw [skew, product_embed]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact ConjugateGradient.Rational.exact_solution (admissible_of_spectrum spectral) hs hb x (hs v).symm

end Tests.ConjugateGradient
