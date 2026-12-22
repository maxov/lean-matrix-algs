import Algorithms.Matrix.Sparse.MulVec.Complexity

/-! Coordinate matrix–vector multiplication with duplicate entries and explicit zeros. -/

namespace Matrix.Sparse
noncomputable section

abbrev mulVec := MatrixAlgorithms.COO.mulVec
abbrev mulVec_program := MatrixAlgorithms.COO.program

/-- Each row sums every stored contribution at that row, including duplicates. -/
theorem mulVec_correct (a : MatrixAlgorithms.COO.Input) :
    mulVec a = List.ofFn (fun i =>
      ∑ j, if i = a.A.row j then a.A.value j * a.x (a.A.col j) else 0) :=
  MatrixAlgorithms.COO.mulVec_eq a

alias mulVec_run := MatrixAlgorithms.COO.mulVec_run
alias mulVec_time := MatrixAlgorithms.COO.mulVec_time
alias mulVec_work := MatrixAlgorithms.COO.mulVec_work

end
end Matrix.Sparse
