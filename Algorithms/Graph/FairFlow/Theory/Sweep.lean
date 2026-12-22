import Algorithms.Graph.Congestion.Theory.Fair
import Algorithms.Matrix.Order.Theory.Prefix

/-! Round a real potential to a separating cut by one signed prefix scan.
Only one divergence computation is needed for all threshold cuts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (s t : V) (p : V → ℝ) (q : ℝ)

def gradient (i : E) := p (G.src i) - p (G.dst i)

def voltage := ∑ i, |G.gradient p i| * G.cap i

def downhill (i : E) := if G.gradient p i < 0 then -G.cap i else G.cap i

theorem net_price (f : E → ℝ) :
    (∑ v, p v * G.net f v) = ∑ i, G.gradient p i * f i := by
  unfold net
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [← mul_assoc,← sum_mul,column,gradient,mul_sub,mul_ite,sum_sub_distrib]

omit [DecidableEq V] [Fintype V] in
theorem downhill_price : (∑ i, G.gradient p i * G.downhill p i) = G.voltage p := by
  apply sum_congr rfl
  intro i _
  unfold downhill
  split
  next lt => rw [abs_of_neg lt,mul_neg,neg_mul]
  next ge => rw [abs_of_nonneg (not_lt.mp ge)]

omit [Fintype V] in
theorem downhill_cut (U : Finset V)
    (strict : ∀ i ∈ U, ∀ j ∉ U, p j < p i) :
    ∑ v ∈ U, G.net (G.downhill p) v = G.cut U := by
  rw [net_sum]
  apply sum_congr rfl
  intro i _
  by_cases a : G.src i ∈ U <;> by_cases b : G.dst i ∈ U
  · simp [cross,a,b]
  · have pos := sub_pos.mpr (strict _ a _ b)
    simp [downhill,gradient,cross,a,b,pos.not_gt]
  · have neg := sub_neg.mpr (strict _ b _ a)
    simp [downhill,gradient,cross,a,b,neg]
  simp [cross,a,b]

theorem pair_price : (∑ v, p v * pair s t q v) = (p s-p t)*q := by
  simp [pair,mul_sub,mul_ite,sum_sub_distrib,sub_mul]

def sweep :=
  negativePrefix p (G.net (G.downhill p) - pair s t q) univ

theorem sweep_spec (nonneg : 0 ≤ q) (cheap : G.voltage p < (p s-p t)*q) :
    let (U,n) := G.sweep s t p q
    Separates s t U ∧ G.cut U < q ∧
      n ≤ Fintype.card V * (orderDepth (Fintype.card V) + 1) := by
  let d := G.net (G.downhill p) - pair s t q
  have bal : ∑ v, d v = 0 := by simp [d,sum_sub_distrib,pair_sum]
  have neg : ∑ v, p v * d v < 0 := by
    simp only [d,Pi.sub_apply,mul_sub,sum_sub_distrib,net_price,downhill_price,pair_price]
    exact sub_neg.mpr cheap
  let U := (G.sweep s t p q).1
  obtain ⟨m,strict,time⟩ := negativePrefix_spec p d univ bal neg
  change (∑ v ∈ U, d v) < 0 at m
  simp only [d,Pi.sub_apply,sum_sub_distrib,pair_sum,
    G.downhill_cut p U (fun i hi j => strict i hi j (mem_univ _))] at m
  rw [card_univ] at time
  refine ⟨?_,?_,time⟩
  · change Separates s t U
    unfold Separates
    split_ifs at m <;> first | exact ⟨by assumption,by assumption⟩ | linarith [G.cut_nonneg U]
  change G.cut U < q
  split_ifs at m <;> linarith [G.cut_nonneg U]

end GraphAlgorithms.Congestion.Network
