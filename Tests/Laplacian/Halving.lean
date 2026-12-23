import Algorithms.Laplacian.Schur.Machine.Solve
import Algorithms.Laplacian.Schur.Theory.Preparation

/-! Smallest nontrivial omission, sharpness of the comparison,
and nested execution down to dimension one. -/
namespace Tests.Laplacian.Halving
open Matrix GraphAlgorithms.Schur GraphAlgorithms.Schur.Rational
open MatrixAlgorithms.Chebyshev (energy)

private def triangle : Mat 3 ℚ := !![2,-1,-1; -1,3/2,-1/2; -1,-1/2,3/2]

#guard Spokes.trim triangle 0 1 2 == 0
#guard Spokes.trim triangle 0 1 1 == 1
#guard Spokes.trim triangle 0 1 0 == -1
#guard (Halving.inner 1).count == 1
#guard (Halving.inner 3).count == 2
#guard ((Halving.plan 3).prepare triangle).query #v[0,1,-1] == #v[0,1,-1]

-- Arithmetic is over the original matrix. Grounding is not necessary.
private theorem triangle_network : Network (real triangle) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num [triangle,real] at *
  intro i
  fin_cases i <;> norm_num [shift,triangle,real,Fin.sum_univ_three]

example : Network (real triangle) ∧
    energy (real triangle).mulVecLin ![0,1,-1] = 4 ∧
    energy (real (Spokes.trim triangle 0)).mulVecLin ![0,1,-1] = 2 := by
  refine ⟨triangle_network,?_⟩
  norm_num [energy,real,triangle,Spokes.trim,Spokes.omitted,Spokes.denominator,mulVec,
    dotProduct,Fin.sum_univ_three]

-- A weighted path with an isolated vertex. This invokes two levels of
-- recursion and discovers a zero pivot at each of the two components.
private def path : Mat 4 ℚ :=
  !![2,-2,0,0; -2,5,-3,0; 0,-3,3,0; 0,0,0,0]

#guard ((Halving.plan 4).prepare path).query #v[6,0,-6,0] == #v[0,-126/41,-208/41,0]
#guard Halving.solve triangle (1/16) (by norm_num) #v[0,2,-2] 0 == #v[0,192/193,-192/193]
#guard Halving.solve (!![2]) (1/16) (by norm_num) #v[1] 0 == #v[1/2]
#guard Halving.solve (0 : Mat 0 ℚ) (1/16) (by norm_num) 0 0 == #v[]

-- Two opposite records of weight 1/2 each would individually pass the
-- omission test. Their aggregate weight 1 exceeds the threshold, so
-- trimming the assembled Laplacian must retain the edge.
private def repeated : GraphAlgorithms.RationalGraph 3 6 where
  src := #v[0,0,1,2,1,2]
  dst := #v[1,2,2,1,1,2]
  weight := #v[1,1,1/2,1/2,100,0]
  nonneg i := by
    fin_cases i <;> first
      | exact zero_le_one
      | exact le_rfl
      | exact (by norm_num : (0:ℚ) ≤ 1/2)
      | exact (by norm_num : (0:ℚ) ≤ 100)

private def assembled :=
  GraphAlgorithms.RationalGraph.matrix repeated.assemble.1

#guard repeated.assemble.2 == 33
#guard assembled 1 1 == 2
#guard assembled 1 2 == -1
#guard Spokes.trim assembled 0 1 2 == -1
#guard Spokes.trim assembled 0 2 1 == -1
#guard (Halving.Preparation.prepare repeated).1.solve (1/16) (by norm_num) #v[0,3,-3] 0 ==
  Halving.solve assembled (1/16) (by norm_num) #v[0,3,-3] 0

open Cslib.GenericRAM RAMLib

private theorem path_network : Network (real path) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num [path,real] at *
  intro i
  fin_cases i <;> norm_num [shift,path,real,Fin.sum_univ_succ]

private noncomputable def system (ε : ℝ) (h : 0 < ε) : Machine.Request :=
  ⟨4,real path,0,![2,1,-3,0],ε,path_network,h⟩

/-- A disconnected network with a nonconstant solution. The starting
state contains just the vectors, tolerance and matrix. Width and peak
are shared across all positive tolerances. -/
example {w : ℕ} (hw : Machine.Request.width 4 ≤ w) {ε : ℝ} (he : 0 < ε) :
    let u := system ε he
    let input := State.initList (M := Cslib.GenericRAM.Algebraic.real) (r := 33) (.inl 0) (Machine.Request.enc.encode u)
    let code := Machine.Request.solver.program 0
    (∃ j, ExecutesSlice w code input (MatrixAlgorithms.vectorEnc.encode (List.ofFn u.value)) j ∧
      j ≤ Machine.Request.budget 4 ε) ∧
    (∀ fuel, Clock.Space w code fuel input (2*Machine.Request.capacityBound 4)) ∧
    Real.sqrt (energy (real path).mulVecLin ((show MatrixAlgorithms.Vec 4 from u.value)-![1,0,-1,0])) ≤ ε * Real.sqrt 5 := by
  intro u input code
  obtain ⟨_,run,peak,acc⟩ := u.solve hw
  refine ⟨run,peak,?_⟩
  have sol : (real path).mulVecLin ![1,0,-1,0] = ![2,1,-3,0] := by
    ext i
    fin_cases i <;> norm_num [path,real,mulVec,dotProduct,Fin.sum_univ_succ]
  have e : energy (real path).mulVecLin (0-![1,0,-1,0]) = 5 := by
    norm_num [energy,path,real,mulVec,dotProduct,Fin.sum_univ_succ]
  rw [← e]
  exact acc _ sol

end Tests.Laplacian.Halving
