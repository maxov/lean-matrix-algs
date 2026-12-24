import Applications.Cut.Nonuniform.Solver.Binary.Work

/-! An asymmetric two-vertex demand, the first nontrivial triangles,
and an inconsistent zero-dimensional problem. -/
namespace Tests.Nonuniform.GramSolver
open SC SC.Solver

private def D (x y : Fin 2) : ℚ := if x = 0 ∧ y = 1 then 1 else 0
private def W := Table.table D

#guard Table.linear W == [-1,1,1,-1]
#guard Table.triples 2 |>.isEmpty
#guard (Table.triples 3).length == 6
#guard (Table.model W 2).length == 10
#guard Table.mass W (Table.matrix 2 [1,0,0,1]) == 2
#guard (Table.normalize W (Table.matrix 2 [1,0,0,1])).rows == [[1/2,0],[0,1/2]]
#guard (solve (n := 0) 0 0 2 (1/10)).isNone

example : ∃ Q, solve D D 2 (1/100) = some Q ∧ Ready D Q ∧ gramCost D Q = 1 := by
  have hd : ∀ x y, 0 ≤ D x y := by intro i j; unfold D; split <;> norm_num
  obtain ⟨Q,run,ready,_⟩ := solve_spec D D (T := 1) (B := 2) (ε := 1/100) hd hd le_rfl
    (by norm_num) ⟨0,1,by decide,by norm_num [D]⟩ (by norm_num)
  refine ⟨Q,run,ready,?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [gramCost_cast,Rat.cast_one,ready.norm]

end Tests.Nonuniform.GramSolver
