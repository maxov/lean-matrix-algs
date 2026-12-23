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

/-- The same width and bit allowance work for any positive accuracy,
even far beyond word precision. The time bound can use the weights. -/
example : ∃ (r : ℕ) (code : Online.Flat.Program r), ∀ n m : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ w B : ℕ, ∀ G : Graph n m, ∃ U : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ T Q : ℕ, T+9 ≤ U ∧ Q ≤ B ∧ Machine.Budget code w (input G ε δ) Q ∧
        Resistance.Request.CheckedOn code w T (input G ε δ)
          (Result G (count n m ε δ) w ε) δ := by
  obtain ⟨r,code,D,i,literals,run⟩ := automatic
  refine ⟨r,code,fun n m δ pos => ?_⟩
  let K := Resistance.Request.Tolerances.round ((7:ℕ)/δ)
  refine ⟨Parameters.width (sizeBound n m K) D,bitCap n m K,fun G => ?_⟩
  refine ⟨setupCap n m K i literals + 165000002000*workCap n m K (Resistance.Request.spread G),?_⟩
  intro ε he small
  obtain ⟨T,ok,limit,_,_,budget,bounded,_⟩ := run G ε δ he small pos
  exact ⟨T,_,limit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right ..)) _),
    bounded,budget,ok⟩

end GraphAlgorithms.Graph.Sparsification.Checks
