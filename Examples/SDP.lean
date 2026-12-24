import Algorithms.Solvers.SDP.Theory.Check

/-! Maximize the correlation x in a two by two matrix with diagonal one.
Minimizing −x lets us use the bounded primal and dual certificate API. -/
namespace Examples.Correlation
open MatrixAlgorithms.SDP MatrixAlgorithms.Ellipsoid Matrix

def P : Pencil 1 2 :=
  ⟨!![1,0;0,1], fun _ => !![0,1;1,0], by decide, fun _ => by decide⟩

def dual : Block 2 ℚ := !![1/2,-1/2;-1/2,1/2]

/-- The exact optimizer and its dual witness can come from anywhere. -/
theorem optimal : P.checkGap ![-1] 3 0 ![1] dual := by decide +kernel

theorem upper (x : Fin 1 → ℝ) (hx : InBox 3 x) (ok : P.Feasible x) : x 0 ≤ 1 := by
  have h := (Pencil.checkGap_sound optimal).2.2 x (by simpa using hx) ok
  simpa [embed,dotProduct,Fin.sum_univ_one] using h

/-- Alternatively, give the solver a strict point and a tolerance.
The result passes the same independent certificate check. -/
theorem automatic (ε : ℚ) (he : 0 < ε) :
    P.checkGap ![-1] 3 ε (P.exactPoint ![-1] 3 ε ![0] 1)
      (P.bounded ![-1] 3 ε 1).Y := by
  refine Pencil.exactPoint_checked _ _ (by norm_num) he ?_ (by norm_num) ?_
  · intro i
    fin_cases i
    norm_num [embed]
  · rw [Pencil.Margin,Pencil.value_embed]
    convert Matrix.PosSemidef.zero (n := Fin 2) (R := ℝ) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Pencil.eval,Fin.sum_univ_one]

end Examples.Correlation
