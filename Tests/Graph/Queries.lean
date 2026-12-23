import Algorithms.Graph.Queries.Run

/-! Query layout, zero boundaries, original units and billing. -/
noncomputable section
namespace GraphAlgorithms.Congestion.QueryTests
open Network Network.Queries
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Network V E)

example : Contract G [] := verified G []

-- The entire vertex set is closed, so its row reports the imbalance.
example (d : V → ℝ) (u : V) : image G d (fun _ => u) u = ∑ v, d v := by
  simp [image,scaleOf,multiplier,block]

-- A loop contributes nothing, parallel edges add and zero edges are harmless.
private def parallel : Network (Fin 2) (Fin 4) where
  src _ := 0
  dst := ![1,1,0,1]
  cap := ![2,3,11,0]
  nonneg i := by fin_cases i <;> norm_num

example : image parallel ![10,-10] id 0 = 2 := by
  norm_num [image,scaleOf,multiplier,block,cut,cross,parallel,Finset.sum_filter,Fin.sum_univ_succ]

example (n k : ℕ) :
    inputSize n k [.forward,.transpose,.forward] = n+k*n+n ∧
    outputSize n k [.forward,.transpose,.forward] = k*n+n+k*n ∧
    serviceTime n 0 k [.forward,.transpose,.forward] =
      k*(19*n+27)+2*(k*(25*n+22))+(4*n+8+k*(29*n+24))+1 := by
  simp [inputSize,outputSize,serviceTime,queryTime,Direction.read,Direction.write,Direction.time]
  omega

-- Feed Rᵀy straight into R. Both answers remain live and the only
-- additional work is one forward product.
open MatrixAlgorithms Cslib.GenericRAM
local notation "N" => Fintype.card V

omit [DecidableEq E] in
example {ps : List (V → V)} {q x a w : ℕ} {s : D} (y : ℕ → V → ℝ)
    (old : Served G ps [.transpose y] q x a s) (wide : 1 < 2^w)
    (afterInput : x + ps.length*N ≤ a)
    (room : a+N+ps.length*N+N+N < 2^w) :
    ∃ t, ExecWithin w (batch N ps.length 0 q [.forward] a (a+N)) s t
        (ps.length*(25*N+22)) ∧
      Served G ps [.transpose y] q x a t ∧
      Served G ps [.forward (dual G ps y)] q a (a+N) t := by
  have data : OutputsSlice s.mem a (inputs ps.length [.forward (dual G ps y)]) := old.results
  exact old.more _ wide data (by omega) le_rfl
    (afterInput.trans (Nat.le_add_right ..)) le_rfl room

end GraphAlgorithms.Congestion.QueryTests
