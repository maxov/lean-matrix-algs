import Algorithms.Solvers.SDP.Theory.JointSpec

/-! Real comparison on a degenerate pencil and exact executable acceptance
of a mixed system. The empty parameter space still requires checking. -/
namespace Tests.Solvers.SDP
open MatrixAlgorithms.SDP MatrixAlgorithms.Ellipsoid Matrix

private def line : Pencil 1 2 :=
  ⟨!![0,0;0,0],fun _ => !![1,0;0,-1],by decide,fun _ => by decide⟩

example : line.Feasible (embed ![0]) := (line.accepted _).mp (by decide +kernel)
example : ¬line.Feasible (embed ![1]) := mt (line.accepted _).mpr (by decide +kernel)
example : ∃ x t Y, line.Certificate (embed ![1]) 1 2 0 x t Y :=
  line.exists_certificate_zero _ (by norm_num) (by norm_num)

example : System.find ([Form.ge (Form.const (-1))] : System 0) 1 1 = none :=
  by decide +kernel
example : (System.find ([] : System 0) 0 1).isSome := by decide +kernel

example (d n : ℕ) (P : Pencil d n) (c : Fin d → ℚ) (w : Joint.Point d n ℚ)
    (h : System.oracle (Joint.system P c 2 100 (1/10)) w = none) :
    ∀ y, InBox 2 y → P.Feasible y →
      embed c ⬝ᵥ embed (Joint.primal w) ≤ embed c ⬝ᵥ y + 1/10 := by
  have bound := Joint.sound (by norm_num) ((System.accepted _ _).mp h)
  simpa using bound.objective

end Tests.Solvers.SDP
