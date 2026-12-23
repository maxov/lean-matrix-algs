import Algorithms.Graph.MaxFlow.Theory.Accelerated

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
    controls le_rfl ratio (by norm_num) (by norm_num) le_rfl (by norm_num) (fun q h _ => oracle q h)).2.1

example : calls 8 1024 = 20 := by decide

example :
    let z := accelerated empty test 0 1 1 4 0 1
    empty.ApproxMax 0 1 1 (z.threshold/(1+1/2)) z.current := by
  have ratio : empty.Ratio 0 := fun i => Fin.elim0 i
  exact (accelerated_spec (T := 4) (Y := 1) (s := 0) (t := 1) (by decide)
    controls le_rfl ratio (by norm_num) (by norm_num) le_rfl (by norm_num)).2.1

private def edge : Network (Fin 2) Unit where
  src _ := 0
  dst _ := 1
  cap _ := 1
  nonneg _ := zero_le_one

private theorem edge_controls : edge.Controls test 1 := by
  intro d bal h
  have bound := h ()
  norm_num [test,Network.cut,Network.cross,edge] at bound
  simp [Fin.sum_univ_succ] at bal
  refine ⟨fun _ => d 0,?_,fun i => by simpa [edge] using bound⟩
  ext v
  fin_cases v <;> simp [Network.net,Network.column,edge]
  linarith

example {ε : ℝ} {Y : ℕ} (lo : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let z := accelerated edge test 0 1 ε 4 1 Y
    edge.ApproxMax 0 1 ε (z.threshold/(1+ε/2)) z.current ∧
      1 ≤ (1+ε)*(z.threshold/(1+ε/2)) := by
  have ratio : edge.Ratio 1 := fun _ => by norm_num [edge]
  intro z
  obtain ⟨sep,good,upper⟩ := accelerated_spec (T := 4) (s := 0) (t := 1) (by decide)
    edge_controls le_rfl ratio (by norm_num) lo hi inv
  change Network.Separates 0 1 z.side at sep
  have cut : edge.cut z.side = 1 := by
    simp [Network.cut,Network.cross,edge,sep.1,sep.2]
  exact ⟨good,cut.symm.le.trans upper⟩

end GraphAlgorithms.Congestion.BoxSimplexTests
