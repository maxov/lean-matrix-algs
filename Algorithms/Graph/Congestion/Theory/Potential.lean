import Algorithms.Graph.Congestion.Theory.Partition

/-! A dyadic partition potential. The scalar function is the sum of the
excesses above dyadic thresholds. Its Lipschitz bound controls new edges
and its superadditivity pays for splitting a block. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset

def penalty (b : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range b, max (x - 2^i) 0

@[simp] theorem penalty_zero (b : ℕ) : penalty b 0 = 0 := by
  apply sum_eq_zero
  intro i _
  exact max_eq_right (by simp)

theorem penalty_nonneg (b : ℕ) (x : ℝ) : 0 ≤ penalty b x :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem penalty_growth (b : ℕ) {x y t : ℝ} (inc : y ≤ x+t) (ht : 0 ≤ t) :
    penalty b y ≤ penalty b x + b*t := by
  have h : (b:ℝ)*t = ∑ _i ∈ range b, t := by simp
  rw [h, penalty, penalty, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => by grind

theorem penalty_super (b : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    penalty b x + penalty b y ≤ penalty b (x+y) := by
  unfold penalty
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have : 0 ≤ (2:ℝ)^i := by positivity
  grind

private theorem penalty_split_aux (b : ℕ) {x y : ℝ} (h : 1 ≤ x) (le : x ≤ y)
    (top : y < 2^b) :
    x ≤ 2 * (penalty b (x+y) - penalty b x - penalty b y) := by
  induction b with
  | zero => simp only [pow_zero] at top; linarith
  | succ b ih =>
    simp only [penalty, sum_range_succ] at *
    have p : 0 ≤ (2:ℝ)^b := by positivity
    by_cases small : y < 2^b
    · have := ih small
      grind
    have sup := penalty_super b (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)
    unfold penalty at sup
    rw [pow_succ] at top
    grind

theorem penalty_split (b : ℕ) {x y : ℝ} (hx : x = 0 ∨ 1 ≤ x) (hy : y = 0 ∨ 1 ≤ y)
    (top : x+y < 2^b) :
    min x y ≤ 2 * (penalty b (x+y) - penalty b x - penalty b y) := by
  rcases hx with rfl | hx
  · simp
  rcases hy with rfl | hy
  · simp
  rcases le_total x y with le|le
  · rw [min_eq_left le]
    exact penalty_split_aux b hx le (by linarith)
  have := penalty_split_aux b hy le (by linarith)
  rw [min_eq_right le, add_comm x y]
  linarith

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]

def mass (k : V → A) (w : V → ℝ) (a : A) := ∑ v with k v = a, w v

def potential (b : ℕ) (k : V → A) (w : V → ℝ) := ∑ a, penalty b (mass k w a)

theorem potential_growth (b : ℕ) (k : V → A) {w u t : V → ℝ}
    (inc : ∀ v, u v ≤ w v + t v) (ht : ∀ v, 0 ≤ t v) :
    potential b k u ≤ potential b k w + b * ∑ v, t v := by
  rw [← sum_fiberwise univ k t, potential, potential, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply penalty_growth
  · unfold mass
    rw [← sum_add_distrib]
    exact sum_le_sum fun v _ => inc v
  exact sum_nonneg fun v _ => ht v

private theorem on_image (b : ℕ) (k : V → A) (w : V → ℝ) :
    ∑ a ∈ univ.image k, penalty b (mass k w a) = potential b k w := by
  apply sum_subset (subset_univ _)
  intro a _ ha
  have empty : univ.filter (fun v => k v = a) = ∅ := by
    ext v
    simp at ha ⊢
    exact ha v
  simp [mass,empty]

theorem potential_label [DecidableEq V] (b : ℕ) (k : V → A) (w : V → ℝ) :
    potential b (label k) w = potential b k w := by
  have ok (x : V) : k (label k x) = k x :=
    Classical.choose_spec (show ∃ y, k y = k x from ⟨x,rfl⟩)
  rw [← on_image, ← on_image b k]
  apply sum_bij (fun v _ => k v)
  · exact fun v _ => mem_image_of_mem k (mem_univ v)
  · intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    simp [ok,label_eq]
  · intro a ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,mem_image_of_mem (label k) (mem_univ v), ok v⟩
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  simp [mass,ok,label_eq]

end GraphAlgorithms.Congestion
