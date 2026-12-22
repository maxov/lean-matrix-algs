import Algorithms.Graph.FairFlow.Theory.Schedule
import Algorithms.Graph.Congestion.Theory.Meter

/-! Capacity bounds on the actual positive networks used in §5.
A positive incident degree contains at least one whole input edge.
No integrality assumption on the capacities is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b : ℕ}

def Window (γ M x : ℝ) := 0 ≤ x ∧ x ≤ M ∧ (x = 0 ∨ γ ≤ x)

variable {γ M x y : ℝ}

theorem Window.mask (h : Window γ M x) (P : Prop) [Decidable P] :
    Window γ M (if P then x else 0) := by
  split
  · exact h
  exact ⟨le_rfl,h.1.trans h.2.1,.inl rfl⟩

theorem Window.add {N : ℝ} (h : Window γ M x) (g : Window γ N y) :
    Window γ (M+N) (x+y) := by
  refine ⟨add_nonneg h.1 g.1,add_le_add h.2.1 g.2.1,?_⟩
  rcases h.2.2 with z|m
  · simpa [z] using g.2.2
  exact .inr (m.trans (le_add_of_nonneg_right g.1))

theorem Window.scale {c : ℝ} (h : Window 1 M x) (lo : γ ≤ c)
    (nn : 0 ≤ c) (le : c ≤ 1) : Window γ M (c*x) := by
  refine ⟨mul_nonneg nn h.1,(mul_le_of_le_one_left h.1 le).trans h.2.1,?_⟩
  rcases h.2.2 with z|m
  · exact .inl (by rw [z,mul_zero])
  exact .inr (lo.trans (le_mul_of_one_le_right nn m))

theorem Window.enlarge {N : ℝ} (h : Window γ M x) (le : M ≤ N) : Window γ N x :=
  ⟨h.1,h.2.1.trans le,h.2.2⟩

theorem Input.degree_window (g : G.Input b) (P : V → V) (v : V) :
    Window 1 (2^b) (G.degree P v) :=
  ⟨G.degree_nonneg _ _,(single_le_sum (fun i _ => G.degree_nonneg P i) (mem_univ v)).trans
    ((G.degree_total_le P).trans g.vol.le),G.degree_gap g.unit P v⟩

theorem Input.supply_window [DecidableEq E] (g : G.Input b) (A R : Finset V) (v : V) :
    Window 1 (2^b) (G.trimSupply A R v) := by
  have whole (i : E) : (G.induced A).cap i = 0 ∨ 1 ≤ (G.induced A).cap i := by
    unfold induced
    dsimp only
    split
    · exact .inr (g.unit _)
    exact .inl rfl
  have sub : (∑ i, (G.induced A).cap i) ≤ ∑ i, G.cap i := by
    apply sum_le_sum
    intro i _
    simp only [induced]
    split; exact le_rfl; exact G.nonneg i
  have le := ((G.induced A).cut_total R).trans sub
  have ub := single_le_sum (fun i _ => (G.induced A).incident_nonneg R i) (mem_univ v)
  rw [incident_total] at ub
  have w : Window 1 (2^b) ((G.induced A).incident R v) :=
    ⟨incident_nonneg _ _ _,by linarith [g.vol],by
      apply sum_gap
      intro e
      unfold column
      split_ifs <;> norm_num <;> exact whole e⟩
  exact w.mask _

def capacityBits (b : ℕ) := 7*b+66

omit [DecidableEq V] in
theorem Input.card_bound (g : G.Input b) :
    Fintype.card V ≤ 2^b ∧ Fintype.card E ≤ 2^b := by
  have v : 4*Fintype.card V^3 ≤ 2^b := by exact_mod_cast g.size
  have e : (Fintype.card E : ℝ) ≤ ∑ i, G.cap i := by
    simpa using sum_le_sum (s := univ) fun i _ => g.unit i
  refine ⟨by have := Nat.le_self_pow (by decide : 3 ≠ 0) (Fintype.card V); omega,?_⟩
  exact_mod_cast (show (Fintype.card E:ℝ) ≤ 2^b by linarith [g.vol,Nat.cast_nonneg (α := ℝ) (Fintype.card E)])

theorem Input.compact_ratio (g : G.Input b) {A : Finset V} {c : Option Bool → V → ℝ}
    {nn : ∀ i v, v ∈ A → 0 ≤ c i v} (pos : 0 < γ) (small : γ ≤ 1)
    (lower : 1/γ ≤ 2^(60+5*b)) (band : ∀ i v, Window γ (2^b+2^b) (c i v)) :
    (G.compact A c nn).Ratio (capacityBits b) := by
  let H := G.compact A c nn
  have num : Fintype.card ↥(live (G.attach A c nn).cap) ≤ 2^(b+2) := by
    rw [Fintype.card_coe]
    apply (card_le_univ _).trans
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,pow_add]
    obtain ⟨n,m⟩ := g.card_bound
    omega
  have ok (i : ↥(live (G.attach A c nn).cap)) : γ ≤ H.cap i ∧ H.cap i ≤ 2^b+2^b := by
    have p : 0 < H.cap i := core_pos _ i
    have range : Window γ (2^b+2^b) (H.cap i) := by
      rcases i with ⟨i|⟨j,v⟩,hi⟩
      · have ub := single_le_sum (fun e _ => G.nonneg e) (mem_univ i)
        have w : Window γ (2^b+2^b) (G.cap i) :=
          ⟨G.nonneg _,by linarith [g.vol,G.nonneg i],.inr (small.trans (g.unit _))⟩
        exact w.mask _
      exact (band j v).mask _
    exact ⟨range.2.2.resolve_left p.ne',range.2.1⟩
  have total : ∑ i, H.cap i ≤ (2:ℝ)^(b+2)*(2^b+2^b) := by
    apply (sum_le_sum (s := univ) fun i _ => (ok i).2).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)
  intro i
  have floor : 1 ≤ (2:ℝ)^(60+5*b)*H.cap i :=
    ((div_le_iff₀ pos).mp lower).trans (mul_le_mul_of_nonneg_left (ok i).1 (by positivity))
  change 2*(∑ e, H.cap e) ≤ _*H.cap i
  rw [show capacityBits b = (b+2)+b+2+(60+5*b)+2 by unfold capacityBits; omega,
    pow_add _ _ 2,pow_add _ _ (60+5*b),pow_add _ _ 2,pow_add _ _ b]
  nlinarith [mul_le_mul_of_nonneg_left floor (by positivity : 0 ≤ (2:ℝ)^(b+2)*2^b),
    show 0 ≤ (2:ℝ)^(b+2)*2^b by positivity]

end GraphAlgorithms.Congestion.Network
