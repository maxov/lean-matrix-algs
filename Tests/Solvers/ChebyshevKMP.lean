import Algorithms.Solvers.Chebyshev.Theory

/-! A valid interval for which the printed second step divides by zero. -/
namespace Tests.ChebyshevKMP
open MatrixAlgorithms MatrixAlgorithms.Chebyshev

-- Koutis–Miller–Peng, arXiv:1003.2958v3 §9, p. 15. With B = I and
-- A = diag(1/8,3/8), the printed second denominator is exactly zero.
example :
    let m := (1:ℚ)/8
    let M := (3:ℚ)/8
    let d := (M+m)/2
    let c := (M-m)/2
    let α := 2/d
    let β := (c*α/2)^2
    α = 8 ∧ β = 1/4 ∧ d - β = 0 := by norm_num

-- The normalized iteration uses 1/d on the first correction and a
-- nonzero denominator 2(M+m)² − (M−m)² on the second.
private def diagonal := Chebyshev.Rational.product (!![1/8, 0; 0, 3/8])
#guard weight ((1:ℚ)/8) (3/8) 2 == 7/16
#guard solve diagonal id #v[1, 0] #v[0, 0] ((1:ℚ)/8) (3/8) 1 == #v[4, 0]
#guard solve diagonal id #v[1, 0] #v[0, 0] ((1:ℚ)/8) (3/8) 2 == #v[48/7, 0]

end Tests.ChebyshevKMP
