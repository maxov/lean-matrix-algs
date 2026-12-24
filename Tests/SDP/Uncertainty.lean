import Applications.SDP.Binary.Uncertainty

/-! Exact maximizing signs at a tie, strict violations and a degenerate solve. -/
namespace Tests.SDP.Uncertainty
open MatrixAlgorithms.SDP.Uncertainty Cslib Cslib.LinearAlgebra

private def A : Matrix (Fin 1) (Fin 2) ℚ := !![1,-2]
private def t := RowTable.ofMatrix A

#guard Binary.query t 1 [0,0] == none
#guard Binary.query t 1 [1/2,0] == none
#guard Binary.query t 1 [0,1] == some [0,3]
#guard Binary.query t 1 [-2,-1] == some [0,-3]
#guard (oracle A 1 ![-2,-1]).map List.ofFn == some [0,-3]
#guard width A 1 == 6
#guard (solve (0 : Matrix (Fin 3) (Fin 0) ℚ) 2 0 (1/100)).isSome

example : ∃ z, solve A 1 ![1,-2] (1/20) = some z ∧
    Feasible A 1 (MatrixAlgorithms.Ellipsoid.embed z) := by
  obtain ⟨z,h,good,_⟩ := solve_spec A ![1,-2] zero_lt_one (show (0:ℚ) < 1/20 by norm_num)
  exact ⟨z,h,good⟩

end Tests.SDP.Uncertainty
