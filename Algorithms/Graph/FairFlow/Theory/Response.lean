import Algorithms.Graph.FairFlow.Theory.Gap
import Algorithms.Matrix.Order.Theory.Fractional

/-! A simultaneous two-sided response to vertex prices. Reserve a budget
for unsaturated edges of S. Spend it by fractional selection, using
the signed price differences. The threshold of the selection gives
a dual vertex potential in the discounted network. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (S : Finset V) (r : ℝ) (p : V → ℝ) (b : ℝ)

def sent (f : E → ℝ) := ∑ i, G.cross S i * f i

def Within (hr : 0 ≤ r) (f : E → ℝ) :=
  (G.discount S r hr).Bounded f 1 ∧ r*G.cut S - G.sent S f ≤ b

def swing (i : E) := 2 * r * (|G.cross S i| * G.cap i)

def priority (i : E) := G.cross S i * G.gradient p i

open Classical in
def offer := allocate univ (G.priority S p) (G.swing S r) b

def trade (x : E → ℝ) (i : E) :=
  if G.cross S i = 0 then -(G.downhill p i)
  else G.cross S i * (r * G.cap i) * (1-2*x i)

def dualPrice (a : ℝ) (v : V) := (if v ∈ S then a else 0) - p v

omit [Fintype V] [Fintype E] in
theorem dual_gradient (a : ℝ) (i : E) :
    G.gradient (dualPrice S p a) i = a * G.cross S i - G.gradient p i := by
  simp only [gradient,dualPrice,cross,mul_sub,mul_ite,mul_one,mul_zero]
  ring

variable {G S r p b} {hr : 0 ≤ r}

omit [Fintype V] in
theorem offer_spec (G : Network V E) (S : Finset V) (p : V → ℝ) (hr : 0 ≤ r) (hb : 0 < b) :
    Optimal univ (G.priority S p) (G.swing S r) b (G.offer S r p b) ∧
      (G.offer S r p b).comparisons ≤ Fintype.card E * (orderDepth (Fintype.card E)+1) := by
  classical
  have m := allocate_spec univ (G.priority S p) (G.swing S r) b hb
    (fun i _ => mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (G.nonneg i)))
  rwa [card_univ] at m

omit [Fintype V] in
theorem trade_bill (G : Network V E) (S : Finset V) (r : ℝ) (p : V → ℝ) (x : E → ℝ) :
    r*G.cut S - G.sent S (G.trade S r p x) = ∑ i, G.swing S r i * x i := by
  rw [cut,mul_sum,sent,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases G.cross_cases S i with z|z|z <;> norm_num [trade,swing,z] <;> ring

omit [Fintype V] in
theorem trade_within (G : Network V E) (S : Finset V) (p : V → ℝ) (hr : 0 ≤ r) (hb : 0 < b) :
    G.Within S r b hr (G.trade S r p (G.offer S r p b).take) := by
  have h := (G.offer_spec S p hr hb).1
  refine ⟨?_,by rw [trade_bill]; exact h.feasible⟩
  intro i
  obtain ⟨lo,hi⟩ := h.range i
  have le : |1-2*(G.offer S r p b).take i| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have nn := G.nonneg i
  have bd := mul_le_of_le_one_right (mul_nonneg hr nn) le
  rcases G.cross_cases S i with z|z|z
  · simpa [discount,trade,z,abs_mul,abs_of_nonneg hr,abs_of_nonneg nn] using bd
  · unfold trade downhill
    split_ifs <;> simp_all [discount,abs_of_nonneg nn]
  simpa [discount,trade,z,abs_mul,abs_of_nonneg hr,abs_of_nonneg nn] using bd

private theorem scalar_dual {c g a x : ℝ} (hi : a < g → x = 1) (lo : g < a → x = 0) :
    (a-g)*(c*(1-2*x)) = |a-g| * c := by
  rcases lt_trichotomy a g with h|h|h
  · rw [hi h,abs_of_neg (sub_neg.mpr h)]
    ring
  · simp [h]
  rw [lo h,abs_of_pos (sub_pos.mpr h)]
  ring

omit [Fintype V] in
theorem trade_dual (G : Network V E) (S : Finset V) (p : V → ℝ) (hr : 0 ≤ r) (hb : 0 < b) :
    let z := G.offer S r p b
    let f := G.trade S r p z.take
    let u := dualPrice S p z.price
    (G.discount S r hr).voltage u = z.price * (r*G.cut S-b) - ∑ i, G.gradient p i * f i := by
  intro z f u
  have h := (G.offer_spec S p hr hb).1
  have eq : z.price * (r*G.cut S - G.sent S f) = z.price*b := by
    unfold f
    rw [trade_bill]
    exact h.tight
  rw [mul_sub,← eq,mul_sub,sub_sub_cancel,sent,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change |G.gradient (dualPrice S p z.price) i| *
    (if G.cross S i = 0 then G.cap i else r*G.cap i) = _
  rw [dual_gradient,← mul_assoc,← sub_mul]
  have hi : z.price < G.priority S p i → z.take i = 1 := h.full i
  have lo : G.priority S p i < z.price → z.take i = 0 := h.empty i
  unfold priority at hi lo
  unfold f trade
  rcases G.cross_cases S i with k|k|k
  · simp only [k,neg_one_mul] at hi lo
    have hh := scalar_dual (c := r*G.cap i) hi lo
    rw [show z.price * G.cross S i - G.gradient p i =
      -(z.price - -G.gradient p i) by rw [k]; ring,abs_neg,ite_eq_right (by rw [k]; norm_num),← hh]
    simp [k]
    ring
  · simp [k,downhill]
    split
    next lt => rw [abs_of_neg lt]; ring
    next ge => rw [abs_of_nonneg (not_lt.mp ge)]; ring
  simp only [k,one_mul] at hi lo
  simpa [k] using (scalar_dual (c := r*G.cap i) hi lo).symm

end GraphAlgorithms.Congestion.Network
