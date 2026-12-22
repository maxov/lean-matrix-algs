import Algorithms.Graph.Congestion.Theory.Variance

/-! Cut certificates for the implicit matrix propagated by the game.
The proof works even when the induced network is disconnected. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset Network
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {w r : V → ℝ} {K X : V → V → ℝ} {G : Network V E} {k c : ℝ}

def discrepancy (S : Finset V) (X : V → V → ℝ) (u : V) :=
  |bit S u - ∑ i ∈ S, X u i|

def Network.Transports (G : Network V E) (w : V → ℝ) (X : V → V → ℝ) (k : ℝ) : Prop :=
  ∀ S, ∑ u, w u * discrepancy S X u ≤ k * G.cut S

def initial (u v : V) : ℝ := if u = v then 1 else 0

theorem Network.initial_transport (G : Network V E) (w : V → ℝ) :
    G.Transports w initial 0 := by
  intro S
  simp [discrepancy,initial,bit]

private theorem triangle_avg (a b x y : ℝ) :
    |a-(x+y)/2| ≤ (|a-x|+|b-y|)/2 + |a-b|/2 := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self (a-x),le_abs_self (b-y),le_abs_self (a-b),
    neg_le_abs (a-x),neg_le_abs (b-y),neg_le_abs (a-b)]

theorem Coupling.transport (h : Coupling r K) (le : ∀ u, r u ≤ w u)
    (old : G.Transports w X k)
    (cost : ∀ S, (∑ u, ∑ v, K u v * |bit S u - bit S v|) ≤ 2*c*G.cut S) :
    G.Transports r (diffuse r K X) (k+c) := by
  intro S
  let x (u : V) := ∑ i ∈ S, X u i
  have point (u : V) : r u * discrepancy S (diffuse r K X) u ≤
      ∑ v, K u v * ((discrepancy S X u + discrepancy S X v)/2 + |bit S u - bit S v|/2) := by
    have eq : r u * ∑ i ∈ S, diffuse r K X u i = ∑ v, K u v * ((x u+x v)/2) := by
      simp only [diffuse,mul_sum,h.average_eq]
      rw [sum_comm]
      simp only [x,← mul_sum,← sum_div,sum_add_distrib]
    rw [discrepancy,← abs_of_nonneg (h.weight u),← abs_mul,mul_sub,eq,
      ← h.row u,sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (h.pos u v)]
    exact mul_le_mul_of_nonneg_left (triangle_avg _ _ _ _) (h.pos u v)
  apply (sum_le_sum (s := univ) fun u _ => point u).trans
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div]
  have avg := h.sum_avg (discrepancy S X)
  simp only [← mul_div_assoc,← sum_div,mul_add,sum_add_distrib] at avg
  have bound := (sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_right (le u)
    (show 0 ≤ discrepancy S X u from abs_nonneg _)).trans (old S)
  linarith [cost S]

omit [DecidableEq V] in
theorem pair_energy (hw : ∀ u, 0 ≤ w u) {u v : V} (hu : 1 ≤ w u) (hv : 1 ≤ w v) :
    SC.energy (X u - X v) ≤ scatter w w X X := by
  have a := single_le_sum (s := univ) (f := fun i => w i * SC.energy (X u - X i))
    (fun i _ => mul_nonneg (hw i) (energy_nn _)) (mem_univ v)
  have b := single_le_sum (s := univ) (f := fun i => w i * ∑ j, w j * SC.energy (X i - X j))
    (fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ =>
      mul_nonneg (hw j) (energy_nn _))) (mem_univ u)
  have z := energy_nn (X u - X v)
  exact ((le_mul_of_one_le_left z hv).trans a).trans
    ((le_mul_of_one_le_left (z.trans ((le_mul_of_one_le_left z hv).trans a)) hu).trans b)

omit [DecidableEq V] in
theorem close_rows (hw : ∀ u, 0 ≤ w u) {u v : V} (hu : 1 ≤ w u) (hv : 1 ≤ w v)
    (small : 4 * (Fintype.card V : ℝ) * scatter w w X X ≤ 1) (S : Finset V) :
    |(∑ i ∈ S, X u i) - (∑ i ∈ S, X v i)| ≤ 1/2 := by
  let f := X u - X v
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
  have le : ∑ i ∈ S, (f i)^2 ≤ scatter w w X X :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sq_nonneg _)).trans (pair_energy hw hu hv)
  have n : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have b := cs.trans (mul_le_mul n le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← sum_sub_distrib]
  change |∑ i ∈ S, f i| ≤ _
  nlinarith [sq_abs (∑ i ∈ S, f i)]

theorem Network.Transports.mixing (h : G.Transports w X k) (hk : 0 ≤ k)
    (gap : ∀ u, w u = 0 ∨ 1 ≤ w u)
    (small : 4 * (Fintype.card V : ℝ) * scatter w w X X ≤ 1) :
    G.Mixing w (4*k) := by
  intro b bal bd
  apply (G.routes_iff _ (by positivity)).mpr
  intro S
  have nw (v : V) : 0 ≤ w v := (abs_nonneg _).trans (bd v)
  have oneSide (U : Finset V) (sep : ∀ u ∈ U, 1 ≤ w u → 1/4 ≤ discrepancy S X u) :
      |∑ u ∈ U, b u| ≤ 4*k*G.cut S := by
    have point (u) (hu : u ∈ U) : |b u| ≤ 4 * (w u * discrepancy S X u) := by
      apply (bd u).trans
      rcases gap u with z|pos
      · simp [z]
      linarith [mul_le_mul_of_nonneg_left (sep u hu pos) (nw u)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum point).trans
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun v _ _ => mul_nonneg (nw v) (abs_nonneg _))).trans (h S)) (by norm_num)
  by_cases big : ∀ u ∈ S, 1 ≤ w u → 1/4 ≤ discrepancy S X u
  · exact oneSide S big
  push Not at big
  obtain ⟨u,hu,pu,low⟩ := big
  have eq : (∑ v ∈ S, b v) = -(∑ v ∈ Sᶜ, b v) :=
    eq_neg_of_add_eq_zero_left ((sum_add_sum_compl S b).trans bal)
  rw [eq,abs_neg]
  apply oneSide
  intro v hv pv
  have nv := mem_compl.mp hv
  simp only [discrepancy,bit,ite_eq_left hu,ite_eq_right nv] at low ⊢
  have close := abs_le.mp (close_rows nw pu pv small S)
  linarith [abs_lt.mp low,neg_le_abs (0 - ∑ i ∈ S, X v i)]

end GraphAlgorithms.Congestion
