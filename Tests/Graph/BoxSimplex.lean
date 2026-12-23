import Algorithms.Graph.MaxFlow.Theory.Bisection

/-! A disconnected instance with a closed test. The positive sign
is an exact dual response at every nonnegative target. -/
noncomputable section
namespace GraphAlgorithms.Congestion.BoxSimplexTests
open Network.MaxFlow.BoxSimplex

private def empty : Network (Fin 2) (Fin 0) where
  src := Fin.elim0
  dst := Fin.elim0
  cap := Fin.elim0
  nonneg i := Fin.elim0 i

private def test : Unit → Finset (Fin 2) := fun _ => {0}

private def query (_ : ℝ) : (Fin 0 → ℝ) × (Unit × Bool → ℝ) :=
  ⟨0,fun j => if j.2 then 1 else 0⟩

example : score empty test 0 1 7 0 ((),true) = 1 ∧ score empty test 0 1 7 0 ((),false) = -1 := by
  norm_num [score,scale,Network.cut,Network.net,Network.pair,Network.signOf,test]

private theorem oracle (q : ℝ) (hq : 0 ≤ q) :
    Saddle empty test 0 1 q (query q).1 (query q).2 (1/(12*1)) := by
  refine ⟨fun i => Fin.elim0 i,⟨fun j => ?_,?_⟩,?_⟩
  · simp only [query]; split <;> norm_num
  · simp only [Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_bool]; simp [query]
  intro z w _ hw
  obtain ⟨nonneg,total⟩ := hw
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique] at total
  simp [payoff,Fintype.sum_prod_type,query,score,scale,Network.cut,
    Network.net,Network.pair,Network.signOf,test]
  rcases hq.eq_or_lt with zero|pos
  · norm_num [← zero]
  field_simp
  linarith [nonneg ((),false)]

private theorem controls : empty.Controls test 1 := by
  intro d bal h
  have zero := h ()
  simp [test,Network.cut] at zero
  simp [Fin.sum_univ_succ,zero] at bal
  refine ⟨0,?_,fun i => Fin.elim0 i⟩
  ext v
  fin_cases v <;> simp [Network.net,zero,bal]

example :
    let z := search empty test 0 1 1 4 0 query (calls 0 1)
    empty.ApproxMax 0 1 1 (z.threshold/(1+1/2)) z.current := by
  have ratio : empty.Ratio 0 := fun i => Fin.elim0 i
  exact (search_approx (T := 4) (Y := 1) (s := 0) (t := 1) (by decide)
    controls le_rfl ratio (by norm_num) (by norm_num) le_rfl (by norm_num) oracle).2.1

example : calls 8 1024 = 20 := by decide

end GraphAlgorithms.Congestion.BoxSimplexTests
