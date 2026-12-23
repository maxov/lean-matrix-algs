import Applications.Cut.Nonuniform.Embedding.Theory.Base
import Algorithms.Cut.Common.Theory.Sweep
import Algorithms.Cut.Common.Theory.FiniteSum

/-!
Finite coarea and sweep rounding. A real-valued score on a finite set gives a
nonnegative combination of cut semimetrics. We select a score, then a cut,
keeping the denominator positive in both selections.
-/

noncomputable section
open Finset UniformCut
namespace SC

/-- Weighted cost, with the sum taken over ordered pairs. -/
def cost {V : Type} [Fintype V] (W d : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, W x y * d x y

/-- The cut semimetric is one exactly when the two vertices are separated. -/
def cut {V : Type} [DecidableEq V] (S : Finset V) (x y : V) : ℝ :=
  if x ∈ S ↔ y ∈ S then 0 else 1

theorem cost_nonneg {V : Type} [Fintype V] {W d : V → V → ℝ}
    (hW : ∀ x y, 0 ≤ W x y) (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ cost W d :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hW x y) (hd x y)

theorem entry_le_cost {V : Type} [Fintype V] {C d : V → V → ℝ}
    (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ d x y)
    (x y : V) : C x y * d x y ≤ cost C d := by
  have h (i j : V) := mul_nonneg (hc i j) (hd i j)
  exact (single_le_sum (f := fun j => C x j * d x j) (fun j _ => h x j)
    (mem_univ y)).trans (single_le_sum (f := fun i => ∑ j, C i j * d i j)
      (fun i _ => sum_nonneg fun j _ => h i j) (mem_univ x))

theorem cut_nonneg {V : Type} [DecidableEq V] (S : Finset V) (x y : V) :
    0 ≤ cut S x y := by
  unfold cut
  split <;> norm_num

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Group the intervals of the uniform sweep by the cut at their left endpoint.
Equal consecutive scores contribute zero. -/
private theorem grid_weights (level : ℝ → Finset V) (a : ℝ) (xs : List ℝ)
    (h : (a :: xs).Pairwise (· ≤ ·)) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, 0 < w S → ∃ t ∈ a :: xs, S = level t) ∧
      ∀ d : Finset V → ℝ, Sweep.area a xs (fun t => d (level t)) = ∑ S, w S * d S := by
  induction xs generalizing a with
  | nil =>
    exact ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim,
      fun _ => by simp [Sweep.area]⟩
  | cons b xs ih =>
    obtain ⟨hab, h⟩ := List.pairwise_cons.mp h
    obtain ⟨w, hw, ht, he⟩ := ih b h
    refine ⟨fun S => (if S = level a then b - a else 0) + w S, ?_, ?_, ?_⟩
    · intro S
      exact add_nonneg (ite_nonneg (sub_nonneg.mpr (hab b List.mem_cons_self)) le_rfl) (hw S)
    · intro S hS
      by_cases hs : S = level a
      · exact ⟨a, List.mem_cons_self, hs⟩
      simp only [ite_eq_right hs, zero_add] at hS
      obtain ⟨t, hmem, heq⟩ := ht S hS
      exact ⟨t, List.mem_cons_of_mem _ hmem, heq⟩
    · intro d
      simp [Sweep.area, he, add_mul, sum_add_distrib, ite_mul]

/-- Translate arbitrary scores to start at zero and apply the common edge coarea formula. -/
theorem threshold_coarea (f : V → ℝ) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, 0 < w S → ∃ t ∈ univ.image f, S = univ.filter fun x => t < f x) ∧
      ∀ x y, |f x - f y| = ∑ S, w S * cut S x y := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim, fun x => isEmptyElim x⟩
  obtain ⟨u, _, hu⟩ := exists_min_image univ f univ_nonempty
  let g (x : V) := f x - f u
  let xs := (univ.image g).toList
  have mem (x : V) : g x ∈ xs := mem_toList.mpr (mem_image_of_mem g (mem_univ _))
  have pos (t : ℝ) (ht : t ∈ xs) : 0 ≤ t := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_toList.mp ht)
    exact sub_nonneg.mpr (hu v hv)
  have ord : (0 :: Sweep.sorted xs).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun t ht => pos t (List.mem_mergeSort.mp ht), Sweep.sorted_pw xs⟩
  let level := fun r => univ.filter fun x => r < g x
  obtain ⟨w, hw, ht, he⟩ := grid_weights level 0 _ ord
  refine ⟨w, hw, ?_, fun x y => ?_⟩
  · intro S hS
    obtain ⟨r, hr, rfl⟩ := ht S hS
    have hr' : r ∈ univ.image g := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact mem_image.mpr ⟨u, mem_univ _, sub_self _⟩
      · exact mem_toList.mp (List.mem_mergeSort.mp hr)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr'
    exact ⟨f v, mem_image_of_mem f hv, by simp [level, g]⟩
  · have edge (r : ℝ) : cut (level r) x y =
        CutCertificate.mag (Sweep.point (g x) r - Sweep.point (g y) r) := by
      by_cases hx : g x ≤ r <;> by_cases hy : g y ≤ r <;>
        simp [cut, level, Sweep.point, CutCertificate.mag_eq_abs, ← not_le, hx, hy]
    rw [← he (fun S => cut S x y)]
    simp_rw [edge]
    rw [Sweep.area_cross xs _ _ pos (mem x) (mem y), CutCertificate.mag_eq_abs,
      show g x - g y = f x - f y from sub_sub_sub_cancel_right _ _ _]

/-- Finite coarea formula with a common family of coefficients for all pairs. -/
theorem coarea (f : V → ℝ) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      ∀ x y, |f x - f y| = ∑ S, w S * cut S x y := by
  obtain ⟨w, hw, _, he⟩ := threshold_coarea f
  exact ⟨w, hw, he⟩

/-- Every cut carrying positive weight is a strict superlevel set at an
observed score, and the coefficients work for any weight matrix. -/
theorem weighted_threshold_coarea (f : V → ℝ) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, 0 < w S → ∃ t ∈ univ.image f, S = univ.filter fun x => t < f x) ∧
      ∀ W, cost W (fun x y => |f x - f y|) = ∑ S, w S * cost W (cut S) := by
  obtain ⟨w, hw, ht, he⟩ := threshold_coarea f
  refine ⟨w, hw, ht, fun W => ?_⟩
  simp only [cost, he, mul_sum]
  rw [sum_comm (f := fun S x => ∑ y, w S * (W x y * cut S x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun y _ => ?_
  exact mul_left_comm _ _ _

/-- The same coefficients work for any weight matrix. -/
theorem weighted_coarea (f : V → ℝ) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      ∀ W, cost W (fun x y => |f x - f y|) = ∑ S, w S * cost W (cut S) := by
  obtain ⟨w, hw, _, he⟩ := weighted_threshold_coarea f
  exact ⟨w, hw, he⟩

/-- A bound on the ratio of two sums is attained or improved at an index
with positive denominator, even if some denominators vanish. -/
theorem select_ratio {ι : Type} [Fintype ι] {X Y : ι → ℝ} {K : ℝ}
    (hc : ∀ i, 0 ≤ X i) (hd : ∀ i, 0 ≤ Y i)
    (hp : 0 < ∑ i, Y i) (hk : ∑ i, X i ≤ K * ∑ i, Y i) :
    ∃ i, 0 < Y i ∧ X i ≤ K * Y i := by
  by_contra! h
  rw [mul_sum] at hk
  refine hk.not_gt (sum_lt_sum ?_ ?_)
  · intro i _
    rcases (hd i).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact hc i
    · exact (h i hpos).le
  · obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨i, hi, h i (lt_of_le_of_ne (hd i) hne.symm)⟩

/-- Sweep a single score to a threshold cut of positive demand with
at most the original ratio. -/
theorem threshold {V : Type} [Fintype V] [DecidableEq V] (C D : V → V → ℝ)
    (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y) (f : V → ℝ) (K : ℝ)
    (hp : 0 < cost D (fun x y => |f x - f y|))
    (hk : cost C (fun x y => |f x - f y|) ≤ K * cost D (fun x y => |f x - f y|)) :
    ∃ t : ℝ, 0 < cost D (cut (univ.filter (fun x => t < f x))) ∧
      cost C (cut (univ.filter (fun x => t < f x))) ≤
        K * cost D (cut (univ.filter (fun x => t < f x))) := by
  obtain ⟨w, hw, ht, he⟩ := weighted_threshold_coarea f
  rw [he] at hp
  rw [he, he] at hk
  obtain ⟨S, hs, hbound⟩ := select_ratio
    (fun S => mul_nonneg (hw S) (cost_nonneg hc (cut_nonneg S)))
    (fun S => mul_nonneg (hw S) (cost_nonneg hd (cut_nonneg S))) hp hk
  have hws := pos_of_mul_pos_left hs (cost_nonneg hd (cut_nonneg S))
  obtain ⟨t, _, rfl⟩ := ht S hws
  refine ⟨t, pos_of_mul_pos_right hs (hw _), (mul_le_mul_iff_right₀ hws).mp ?_⟩
  rwa [mul_left_comm (w _) K]

/-- Select one score from a finite average and then one cut from its
coarea decomposition. No loss in the ratio is needed. -/
theorem sweep {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y)
    (F : Ω → V → ℝ) (K : ℝ)
    (hp : 0 < av (fun ω => cost D (fun x y => |F ω x - F ω y|)))
    (hk : av (fun ω => cost C (fun x y => |F ω x - F ω y|)) ≤
      K * av (fun ω => cost D (fun x y => |F ω x - F ω y|))) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧ cost C (cut S) ≤ K * cost D (cut S) := by
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by positivity
  unfold av RAMLib.Random.mean at hp hk
  rw [div_pos_iff_of_pos_right hΩ] at hp
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hΩ] at hk
  obtain ⟨ω, hpos, hle⟩ := select_ratio
    (fun _ => cost_nonneg hc fun _ _ => abs_nonneg _)
    (fun _ => cost_nonneg hd fun _ _ => abs_nonneg _) hp hk
  obtain ⟨t, ht⟩ := threshold C D hc hd (F ω) K hpos hle
  exact ⟨univ.filter (fun x => t < F ω x), ht⟩

end SC
