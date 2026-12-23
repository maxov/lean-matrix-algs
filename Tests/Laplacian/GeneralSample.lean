import Algorithms.Laplacian.Sparsification.Automatic

/-! A single program handles an arbitrary graph, including isolated vertices.
Exercise both sides of the edge-count test at the same field tolerances. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Checks
open Machine.General Resistance.Request.Tolerances RAMLib

private theorem parameters (n m : ℕ) :
    dims n m 7 (1/2) (1/8) = ⟨n,m,64,2⟩ := by
  have ek : exponent ((7:ℕ)/(1/8)) = 6 := by norm_num [exponent]; decide
  have ey : exponent (1/(1/2)) = 1 := by norm_num [exponent]; decide
  rw [dims,Resistance.Request.Tolerances.round,Resistance.Request.Tolerances.round,ek,ey]
  rfl

example : count 4 1000000 (1/2) (1/8) = 82944 := by
  rw [count,parameters]
  decide

example (W : ℝ) :
    count 4 4 (1/2) (1/8) = 4 ∧ fuel (dims 4 4 7 (1/2) (1/8)) W = 6 := by
  rw [count,parameters]
  constructor
  · decide
  rw [fuel,ite_eq_right (by decide)]

example : ∃ (r : ℕ) (code : Online.Flat.Program r),
    ∀ {n : ℕ} (G : Graph n 0), ∃ w T,
      Resistance.Request.CheckedOn code w T (input G (1/2) (1/8)) (Result G 0 w (1/2)) (1/8) ∧
      ∀ two : 2^1 < 2^w, Online.QueryLimit (Online.Flat.step (Online.Source.coin w two) code)
        (0,Machine.initialState r (input G (1/2) (1/8))) 0 := by
  obtain ⟨r,code,D,i,literals,ok⟩ := automatic
  refine ⟨r,code,?_⟩
  intro n G
  obtain ⟨T,good,_,small,_,budget,_,bypass⟩ := ok G (1/2) (1/8) (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.eq_zero_of_le_zero small] at good
  unfold Machine.Budget at budget
  rw [(bypass (Nat.eq_zero_of_le_zero small)).2] at budget
  exact ⟨_,T,good,budget⟩

end GraphAlgorithms.Graph.Sparsification.Checks
