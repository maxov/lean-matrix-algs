import Algorithms.Graph.FairFlow.Theory.Readout

/-! A round of the fair-flow algorithm. Anchor the prices so that
both terminals have the same price. This allows the flow value to
be chosen by the response instead of guessing it. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V) (s t : V)
  (S : Finset V) (r b : ℝ)

def imbalance (f : E → ℝ) := G.net f - pair s t (G.sent S f)

def anchored (p : V → ℝ) (v : V) := p v - (if v ∈ S then p s - p t else 0)

def Monitored := Separates s t S ∧ ∀ i, (s ∈ C i ↔ t ∈ C i) ∨ G.cut S ≤ G.cut (C i)

def exchange (hr : 0 ≤ r) (w : I × Bool → ℝ) : Finset V ⊕ (E → ℝ) :=
  let p := anchored s t S (G.prices C w)
  let z := G.offer S r p b
  let f := G.trade S r p z.take
  if (∑ i, G.gradient p i * f i) ≤ 0 then .inr f
  else .inl ((G.discount S r hr).sweep s t (dualPrice S p z.price) (r*G.cut S-b)).1

def Improved (hr : 0 ≤ r) (Z : Finset V) :=
  Separates s t Z ∧ (G.discount S r hr).cut Z < r*G.cut S-b

variable {G C s t S r b} {hr : 0 ≤ r}

theorem anchored_price (G : Network V E) (s t : V) (S : Finset V) (p : V → ℝ) (f : E → ℝ) :
    ∑ v, p v * G.imbalance s t S f v = ∑ i, G.gradient (anchored s t S p) i * f i := by
  rw [← net_price]
  simp only [imbalance,anchored,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,pair_price,
    ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,net_sum,sent]

omit [Fintype V] [Fintype I] in
theorem Monitored.inRange (h : G.Monitored C s t S) {f : E → ℝ} (bd : G.Bounded f 1) :
    G.InRange C (G.imbalance s t S f) := by
  have m := bd.cut_le S
  rw [net_sum,one_mul] at m
  change |G.sent S f| ≤ G.cut S at m
  intro i
  simp only [imbalance,Pi.sub_apply,sum_sub_distrib,pair_sum]
  have n := bd.cut_le (C i)
  rw [one_mul] at n
  apply (abs_sub _ _).trans
  rw [two_mul]
  apply add_le_add n
  have l := h.2 i
  by_cases a : s ∈ C i <;> by_cases b : t ∈ C i <;> simp [a,b,G.cut_nonneg] at l ⊢
  · exact m.trans l
  exact m.trans l

omit [Fintype V] in
theorem Within.bounded {f : E → ℝ} (h : G.Within S r b hr f) (le : r ≤ 1) :
    G.Bounded f 1 := by
  intro i
  apply (h.1 i).trans
  rw [one_mul,one_mul]
  change (if G.cross S i = 0 then G.cap i else r*G.cap i) ≤ _
  split
  · exact le_rfl
  exact mul_le_of_le_one_left (G.nonneg i) le

theorem exchange_spec (h : G.Monitored C s t S) (hr : 0 ≤ r) (hb : 0 < b)
    (w : I × Bool → ℝ) :
    match G.exchange C s t S r b hr w with
    | .inl Z => G.Improved s t S r b hr Z
    | .inr f => G.Within S r b hr f ∧
        (∑ j, w j * G.readout C (G.imbalance s t S f) j) ≤ 0 := by
  let p := anchored s t S (G.prices C w)
  let z := G.offer S r p b
  let f := G.trade S r p z.take
  let u := dualPrice S p z.price
  let H := G.discount S r hr
  have price : p s = p t := by simp [p,anchored,h.1.1,h.1.2]
  have price' : u s - u t = z.price := by simp [u,dualPrice,h.1.1,h.1.2,price]
  unfold exchange
  dsimp only
  by_cases good : (∑ i, G.gradient p i * f i) ≤ 0
  · rw [ite_eq_left good]
    exact ⟨G.trade_within S p hr hb,by rw [prices_eq,anchored_price]; exact good⟩
  · rw [ite_eq_right good]
    have gt : 0 < ∑ i, G.gradient p i * f i := not_le.mp good
    have cheap : H.voltage u < (u s-u t)*(r*G.cut S-b) := by
      rw [price']
      exact lt_of_eq_of_lt (G.trade_dual S p hr hb) (sub_lt_self _ gt)
    have nn : 0 ≤ H.voltage u := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (H.nonneg i)
    have nz : 0 ≤ r*G.cut S-b := by
      have pos := nn.trans_lt cheap
      rw [price'] at pos
      exact nonneg_of_mul_nonneg_right pos.le
        (lt_of_le_of_ne (G.offer_spec S p hr hb).1.nonneg (by
          change 0 ≠ z.price
          intro e
          rw [← e,zero_mul] at pos
          exact lt_irrefl _ pos))
    have cut := H.sweep_spec s t u (r*G.cut S-b) nz cheap
    exact ⟨cut.1,cut.2.1⟩

end GraphAlgorithms.Congestion.Network
