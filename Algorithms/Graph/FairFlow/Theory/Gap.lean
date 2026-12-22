import Algorithms.Graph.FairFlow.Theory.Sweep

/-! An upper bound on the remaining deficit without maintaining
a path decomposition. Discount the edges of the current cut S
by a factor r. A cheaper cut in this graph pays for an update. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (S : Finset V) (r : ℝ)

def discount (hr : 0 ≤ r) : Network V E where
  src := G.src
  dst := G.dst
  cap i := if G.cross S i = 0 then G.cap i else r * G.cap i
  nonneg i := by split; exact G.nonneg i; exact mul_nonneg hr (G.nonneg i)

def Gap (s t : V) (hr : 0 ≤ r) (D : ℝ) :=
  ∀ Z, Separates s t Z → r * G.cut S ≤ D + (G.discount S r hr).cut Z

variable {G S r} {s t : V} {hr : 0 ≤ r} {D u : ℝ}

omit [Fintype E] [Fintype V] in
theorem cross_cases (G : Network V E) (S : Finset V) (i : E) :
    G.cross S i = -1 ∨ G.cross S i = 0 ∨ G.cross S i = 1 := by
  unfold cross
  split_ifs <;> norm_num

omit [Fintype V] in
theorem discount_self (G : Network V E) (S : Finset V) (hr : 0 ≤ r) :
    (G.discount S r hr).cut S = r * G.cut S := by
  rw [cut,cut,mul_sum]
  apply sum_congr rfl
  intro i _
  change |G.cross S i| * (if G.cross S i = 0 then G.cap i else r * G.cap i) = _
  split
  next h => simp [h]
  exact mul_left_comm _ _ _

omit [Fintype V] in
theorem Gap.initial (le : r ≤ 1) (s t : V) (S : Finset V) (G : Network V E) (hr : 0 ≤ r) :
    G.Gap S r s t hr (G.cut S) := fun Z _ =>
  (mul_le_of_le_one_left (G.cut_nonneg S) le).trans
    (le_add_of_nonneg_right ((G.discount S r hr).cut_nonneg Z))

omit [Fintype V] in
/-- The potential drops by at least the improvement measured at
the stricter discount u. This holds for every comparator Z. -/
theorem discount_change (G : Network V E) (S T Z : Finset V)
    (hb : u ≤ r) (le : r ≤ 1) (lo : 0 ≤ u) (hr : 0 ≤ r) :
    r * G.cut T - (G.discount T r hr).cut Z +
      (u*G.cut S - (G.discount S u lo).cut T) ≤
    r * G.cut S - (G.discount S r hr).cut Z := by
  simp only [cut,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hn := G.nonneg i
  have a := mul_le_mul_of_nonneg_right hb hn
  have b := mul_le_of_le_one_left hn le
  change r * (|G.cross T i| * G.cap i) -
    |G.cross Z i| * (if G.cross T i = 0 then G.cap i else r * G.cap i) +
    (u * (|G.cross S i| * G.cap i) -
      |G.cross T i| * (if G.cross S i = 0 then G.cap i else u * G.cap i)) ≤
    r * (|G.cross S i| * G.cap i) -
      |G.cross Z i| * (if G.cross S i = 0 then G.cap i else r * G.cap i)
  have cases (X : Finset V) : G.cross X i = 0 ∨ (G.cross X i ≠ 0 ∧ |G.cross X i| = 1) := by
    rcases G.cross_cases X i with z|z|z <;> norm_num [z]
  rcases cases S with x|⟨x,xx⟩ <;> rcases cases T with y|⟨y,yy⟩ <;>
    rcases cases Z with z|⟨z,zz⟩ <;>
      simp_all only [ite_true,ite_false,abs_zero,zero_mul,one_mul,mul_zero] <;>
      linarith

omit [Fintype V] in
theorem Gap.progress (h : G.Gap S r s t hr D) (hb : u ≤ r) (le : r ≤ 1) (lo : 0 ≤ u)
    {T : Finset V} (gain : (G.discount S u lo).cut T < u*G.cut S - D/4) :
    G.Gap T r s t hr (D - D/4) := by
  intro Z hz
  linarith [G.discount_change S T Z hb le lo hr,h Z hz,gain]


omit [Fintype V] in
theorem Gap.weaken (h : G.Gap S r s t hr D) (hu : 0 ≤ u) (le : u ≤ r) :
    G.Gap S u s t hu D := by
  intro Z hz
  have comp : (G.discount S r hr).cut Z - (G.discount S u hu).cut Z ≤ (r-u)*G.cut S := by
    rw [cut,cut,cut,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    change |G.cross Z i| * (if G.cross S i = 0 then G.cap i else r * G.cap i) -
      |G.cross Z i| * (if G.cross S i = 0 then G.cap i else u * G.cap i) ≤ _
    by_cases m : G.cross S i = 0
    · simp [m]
    have eq : |G.cross S i| = 1 := by
      rcases G.cross_cases S i with h|h|h <;> first | contradiction | simp [h]
    have nn := mul_nonneg (sub_nonneg.mpr le) (G.nonneg i)
    simp only [ite_eq_right m,eq,one_mul,← mul_sub,← sub_mul]
    apply mul_le_of_le_one_left nn
    rcases G.cross_cases Z i with h|h|h <;> norm_num [h]
  linarith [h Z hz]

omit [Fintype V] in
theorem discount_improves (hr : 0 ≤ r) (le : r ≤ 1) {T : Finset V}
    (gain : (G.discount S r hr).cut T < r * G.cut S) : G.cut T < G.cut S := by
  have b : r * G.cut T ≤ (G.discount S r hr).cut T := by
    rw [cut,mul_sum]
    apply sum_le_sum
    intro i _
    change _ ≤ |G.cross T i| * (if G.cross S i = 0 then G.cap i else r * G.cap i)
    rw [mul_left_comm r]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split
    · exact mul_le_of_le_one_left (G.nonneg _) le
    exact le_rfl
  exact lt_of_mul_lt_mul_left (b.trans_lt gain) hr

end GraphAlgorithms.Congestion.Network
