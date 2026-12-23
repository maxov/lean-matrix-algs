import Algorithms.Graph.Basic.Theory.Units
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounded potentials on disconnected graphs

Shift each positive component by a constant to control the absolute
potential using only the total energy. The proof clips real values to
each edge's interval. Their sum advances at least as fast as the input
on that interval. Taking the running maximum of the difference therefore
gives a shift that agrees at the endpoints of every positive edge.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Center
open MatrixAlgorithms Finset
variable {n m : ℕ} (G : Graph n m) (x : Vec n)

private def gap (e : Fin m) :=
  if 0 < G.weight e then |x (G.dst e) - x (G.src e)| else 0

private def clip (e : Fin m) (t : ℝ) :=
  let a := min (x (G.src e)) (x (G.dst e))
  let b := max (x (G.src e)) (x (G.dst e))
  if 0 < G.weight e then max a (min b t) - a else 0

private theorem clip_bounds (e : Fin m) (t : ℝ) :
    0 ≤ clip G x e t ∧ clip G x e t ≤ gap G x e := by
  unfold clip gap
  split
  · rw [← max_sub_min_eq_abs]
    exact ⟨sub_nonneg.mpr (le_max_left ..),
      sub_le_sub (max_le (min_le_max ..) (min_le_left ..)) le_rfl⟩
  exact ⟨le_rfl,le_rfl⟩

private theorem clip_mono (e : Fin m) : Monotone (clip G x e) := by
  intro s t le
  unfold clip
  split
  · exact sub_le_sub (max_le_max le_rfl (min_le_min le_rfl le)) le_rfl
  exact le_rfl

private def residual (i : Fin n) := x i - ∑ e, clip G x e (x i)

private theorem falls (e : Fin m) (pos : 0 < G.weight e) {i j : Fin n}
    (lo : min (x (G.src e)) (x (G.dst e)) ≤ x i) (le : x i ≤ x j)
    (hi : x j ≤ max (x (G.src e)) (x (G.dst e))) :
    residual G x j ≤ residual G x i := by
  have one : x j - x i = clip G x e (x j) - clip G x e (x i) := by
    simp only [clip,ite_eq_left pos,min_eq_right hi,min_eq_right (le.trans hi),
      max_eq_right lo,max_eq_right (lo.trans le),sub_sub_sub_cancel_right]
  have many := single_le_sum (f := fun a => clip G x a (x j) - clip G x a (x i))
    (fun a _ => sub_nonneg.mpr (clip_mono G x a le)) (mem_univ e)
  rw [← one, sum_sub_distrib] at many
  unfold residual
  linarith

private def below (i : Fin n) := univ.filter fun j => x j ≤ x i

private theorem self (i : Fin n) : i ∈ below x i := by simp [below]

private def offset (i : Fin n) := (below x i).sup' ⟨i,self x i⟩ (residual G x)

private theorem offset_le (e : Fin m) (pos : 0 < G.weight e) {i j : Fin n}
    (lo : min (x (G.src e)) (x (G.dst e)) ≤ x i)
    (hi : x j ≤ max (x (G.src e)) (x (G.dst e))) :
    offset G x j ≤ offset G x i := by
  apply sup'_le
  intro u hu
  rcases le_total (x u) (x i) with a|a
  · exact le_sup' _ (show u ∈ below x i from mem_filter.mpr ⟨mem_univ _,a⟩)
  exact (falls G x e pos lo a ((mem_filter.mp hu).2.trans hi)).trans
    (le_sup' _ (self x i))

private theorem gap_energy :
    (∑ e, gap G x e)^2 ≤ m * G.energy x / G.unitWeight := by
  have cs : (∑ e, gap G x e)^2 ≤ m * ∑ e, gap G x e ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (gap G x)
  apply cs.trans
  rw [le_div_iff₀ G.unitWeight_pos,mul_assoc,energy_eq,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun e _ => ?_
  rcases (G.nonneg e).eq_or_lt with zero|pos
  · simp [gap,← zero]
  rw [gap,ite_eq_left pos,abs_sub_comm,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (G.unitWeight_le pos) (sq_nonneg _)

/-- This transformation is only used in the analysis. The algorithm
does not need component labels or paths, even for isolated vertices. -/
theorem bounded : ∃ y : Vec n,
    (∀ e, 0 < G.weight e → y (G.src e) - y (G.dst e) = x (G.src e) - x (G.dst e)) ∧
    ∀ i, y i ^ 2 ≤ m * G.energy x / G.unitWeight := by
  refine ⟨fun i => x i - offset G x i,?_,?_⟩
  · intro e pos
    have same : offset G x (G.src e) = offset G x (G.dst e) := le_antisymm
      (offset_le G x e pos (min_le_right ..) (le_max_left ..))
      (offset_le G x e pos (min_le_left ..) (le_max_right ..))
    simp only [same,sub_sub_sub_cancel_right]
  intro i
  have nn : 0 ≤ x i - offset G x i := by
    apply sub_nonneg.mpr
    apply sup'_le
    intro j hj
    exact (sub_le_self _ (sum_nonneg fun e _ => (clip_bounds G x e _).1)).trans
      (mem_filter.mp hj).2
  have lo : residual G x i ≤ offset G x i := le_sup' _ (self x i)
  have le : x i - offset G x i ≤ ∑ e, gap G x e := by
    unfold residual at lo
    exact (sub_le_comm.mp lo).trans (sum_le_sum fun e _ => (clip_bounds G x e _).2)
  exact (pow_le_pow_left₀ nn le 2).trans (gap_energy G x)

end GraphAlgorithms.Graph.Sparsification.Center
