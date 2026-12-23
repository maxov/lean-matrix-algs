import Applications.Discrepancy.Projection.Theory.ColumnScan
import Applications.Discrepancy.Gaussian.Theory.Charpoly
import Applications.Discrepancy.Analysis.Theory.Snap

/-! Executable regression tests for the rational primitives. -/
namespace MatrixDiscrepancy.Examples
open MatrixDiscrepancy MatrixDiscrepancy.Gaussian.Exact
open MatrixDiscrepancy.RationalProjector

-- A zero in the upper left forces a row swap. The determinant is -3-3i.
def swapExample : Table 2 := !![(0,0), (1,1); (3,0), (2,0)]
#guard evaluate swapExample == (-3,-3)
#guard inverse swapExample 0 1 == (1/3,0)
#guard coeffRun swapExample == #v[(-3,-3), (-2,0), (1,0)]
#guard coeffRun (0 : Table 0) == #v[(1,0)]
#guard coeffRun (scalarR 2 1) == #v[(1,0), (-2,0), (1,0)]

-- A rank-one Hermitian matrix with eigenvalues 0 and 2.
def edgeExample : Table 2 := !![(1,0), (0,1); (0,-1), (1,0)]
#guard psd edgeExample
#guard evaluate edgeExample == (0,0)
#guard inverse edgeExample 0 0 == (0,0)
#guard (coeffRun edgeExample)[1] == (-2,0)

-- A Hermitian matrix with one negative eigenvalue.
#guard !(psd (!![(1,0), (2,0); (2,0), (1,0)] : Table 2))

-- The first and third rows are independent. The second is redundant.
def rowsExample : Matrix (Fin 3) (Fin 2) ℚ := !![1,0; 2,0; 0,1]
#guard (RowSelect.select rowsExample).1 == ({0,2} : Finset (Fin 3))
#guard (RowSelect.select rowsExample).2.length == 3

-- k = 2 gives mesh 1/64. Halfway cases round toward +∞.
#guard rndRat 2 (1/128) == 1/64
#guard rndRat 2 (-1/128) == 0
#guard rndRat 2 (1/4) == 1/4

-- The first nonzero kernel column is the second. Dependence and ties are allowed.
open MatrixDiscrepancy.RationalProjector.RowSelect
#guard scanColumns (!![(1:ℚ),0]) (fun _ => 1) 0 == (some (1, ![0,1]), 2)
#guard scanColumns (!![(0:ℚ),0]) (fun _ => 1) 0 == (some (0, ![1,0]), 1)
#guard scanColumns (!![(1:ℚ),0,0,0; 2,0,0,0]) (fun _ => 1) 0 == (some (1, ![0,1,0,0]), 2)
#guard scanColumns (!![(1:ℚ),0,0,0; 0,1,0,0]) (fun _ => 1) 0 == (some (2, ![0,0,1,0]), 3)

-- The pivot check includes an empty basis and a vanishing second pivot.
#guard MatrixAlgorithms.Elimination.nonsingular (0 : Matrix (Fin 0) (Fin 0) ℚ)
#guard !(MatrixAlgorithms.Elimination.nonsingular (!![(1:ℚ),2; 2,4]))
#guard rationalInverse (!![(1:ℚ),2; 2,4]) == 0
#guard rationalInverse (!![(0:ℚ),2; 3,1]) == !![-1/6,1/3; 1/2,0]
#guard projection (!![(1:ℚ),1]) ![1,2] == !![1/3,-2/3; -1/3,2/3]
#guard scanColumns (0 : Matrix (Fin 0) (Fin 0) ℚ) (fun _ => 1) 0 == (none, 0)

-- Exact comparisons bracket the square root from below.
#guard let q := search (!![(4,0)] : Table 1); 99/50 ≤ q ∧ q ≤ 2

end MatrixDiscrepancy.Examples
