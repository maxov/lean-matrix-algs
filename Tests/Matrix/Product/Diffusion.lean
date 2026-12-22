import Algorithms.Matrix.Sparse.Diffusion.Run

/-! A self-loop contributes twice to the diagonal debit. Parallel
entries remain separate, and an isolated row has zero denominator. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion

private def sends : COO 3 3 3 := ⟨![0,0,1],![1,1,1],![1,2,1]⟩

example : endpointSum sends = ![3,5,0] := by
  funext i
  fin_cases i <;> norm_num [endpointSum,Kernel.scattered,sends,Fin.sum_univ_succ]

example : residual sends ![6,10,0] = ![1/2,1/2,0] := by
  funext i
  fin_cases i <;> norm_num [residual,endpointSum,Kernel.scattered,sends,Fin.sum_univ_succ]

example : (cells sends ![6,10,0]).length = 30 := by rw [length]

example : normalized (![6,10,0] : Vec 3) sends.col sends.value = ![1/10,1/5,1/10] := by
  funext i
  fin_cases i <;> norm_num [normalized,sends]

end MatrixAlgorithms.COO.Diffusion
