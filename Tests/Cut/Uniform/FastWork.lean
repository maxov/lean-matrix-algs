import Applications.Cut.Uniform.SparseTests.RAM.FastWork

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms Work CutCertificate
variable (n d c : ℕ)
noncomputable section

example : (measured ([] : List ((Fin 0 ⊕ Fin 1) × Fin 0))
    Fin.elim0 0 (fun _ => 7) Fin.elim0 n d c).next = [7] := by
  rw [next_eq]
  simp [List.ofFn_succ,pack,Metered.fast,Weights.step]

end
end UniformCut.SparseTests.RAM
