import Algorithms.Graph.Congestion.Theory.Median
import Algorithms.Foundations.Probability.SignMoments

/-! Reversible couplings for simultaneous weighted averaging. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V : Type} [Fintype V] {w : V → ℝ} {K : V → V → ℝ}

structure Coupling (w : V → ℝ) (K : V → V → ℝ) : Prop where
  pos : ∀ u v, 0 ≤ K u v
  symm : ∀ u v, K u v = K v u
  row : ∀ u, ∑ v, K u v = w u

theorem Coupling.col (h : Coupling w K) (v : V) : ∑ u, K u v = w v :=
  (sum_congr rfl (fun u _ => h.symm u v)).trans (h.row v)

theorem Coupling.weight (h : Coupling w K) (v : V) : 0 ≤ w v :=
  (h.row v) ▸ sum_nonneg (fun u _ => h.pos v u)

theorem Coupling.sum_avg (h : Coupling w K) (x : V → ℝ) :
    ∑ u, ∑ v, K u v * ((x u + x v)/2) = ∑ u, w u * x u := by
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← sum_mul,h.row]
  rw [sum_comm (f := fun u v => K u v * x v)]
  simp only [← sum_mul,h.col]
  ring

def average (w : V → ℝ) (K : V → V → ℝ) (x : V → ℝ) (u : V) :=
  (∑ v, K u v * ((x u + x v)/2)) / w u

theorem Coupling.average_eq (h : Coupling w K) (x : V → ℝ) (u : V) :
    w u * average w K x u = ∑ v, K u v * ((x u + x v)/2) := by
  unfold average
  by_cases z : w u = 0
  · have e := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun v _ => h.pos u v)).mp ((h.row u).trans z)
    simp [z,fun v => e v (mem_univ v)]
  exact mul_div_cancel₀ _ z

theorem Coupling.drop (h : Coupling w K) (x : V → ℝ) (a : ℝ) :
    ∑ u, w u * (average w K x u - a)^2 +
      (∑ u, ∑ v, K u v * (x u - x v)^2) / 4 ≤ ∑ u, w u * (x u - a)^2 := by
  rw [← h.sum_avg (fun u => (x u - a)^2),sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  let y := average w K x u
  have e : ∑ v, K u v * (2*(y-a)*((x u+x v)/2) + (a^2-y^2)) =
      w u * (y-a)^2 := by
    simp only [mul_add,mul_left_comm (K u _) (2*(y-a)),sum_add_distrib,← mul_sum,
      ← sum_mul,h.row]
    rw [← h.average_eq]
    unfold y
    ring
  rw [← e,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  linarith only [mul_nonneg (h.pos u v) (sq_nonneg ((x u+x v)/2-y))]

namespace Network
variable [DecidableEq V] {E : Type} [Fintype E] {G : Network V E}
  {W L : Finset V} {d : V → ℝ} {M : V → V → ℝ} {k : ℝ}

/-- Symmetrize directed matches and leave all unused weight on the diagonal. -/
def completeMatching (w : V → ℝ) (M : V → V → ℝ) (u v : V) :=
  M u v + M v u + if u = v then w u - (∑ x, M u x) - (∑ x, M x u) else 0

theorem Matching.coupling
    (h : G.Matching M (leftMass W L d) (masked (W \ L) d) k) (nd : ∀ v, 0 ≤ d v) :
    let K := completeMatching (masked W d) M
    Coupling (masked W d) K ∧ (∀ u v, M u v ≤ K u v) ∧
      (∀ S, (∑ u, ∑ v, K u v * |bit S u - bit S v|) ≤ 2*k*G.cut S) ∧
      (entries K).card ≤ 2*(entries M).card + W.card := by
  let r u := masked W d u - (∑ v, M u v) - (∑ v, M v u)
  have nr (u) : 0 ≤ r u := by
    have c := h.col u
    unfold r
    rw [h.row]
    by_cases a : u ∈ W <;> by_cases l : u ∈ L <;>
      simp [leftMass,masked,a,l] at c ⊢ <;> linarith [nd u]
  let K u v := M u v + M v u + if u = v then r u else 0
  have le (u v) : M u v ≤ K u v := by
    unfold K
    split <;> linarith [h.pos v u,nr u]
  have joint : Coupling (masked W d) K := by
    refine ⟨fun u v => (h.pos u v).trans (le u v),?_,?_⟩
    · intro u v
      by_cases e : u = v
      · rw [e]
      simp [K,e,Ne.symm e,add_comm]
    · intro u
      simp [K,sum_add_distrib,r]
  refine ⟨joint,le,?_,?_⟩
  case refine_2 =>
    let D := W.image fun u => (u,u)
    have sub : entries K ⊆ (entries M ∪ (entries M).image Prod.swap) ∪ D := by
      rintro ⟨u,v⟩ mem
      have nz : K u v ≠ 0 := by simpa [entries] using mem
      by_cases e : u = v
      · subst v
        have hw : u ∈ W := by
          by_contra bad
          have ub := (single_le_sum (fun x _ => joint.pos u x) (mem_univ u)).trans (joint.row u).le
          simp [masked,bad] at ub
          exact nz (le_antisymm ub (joint.pos _ _))
        exact mem_union_right _ (mem_image_of_mem _ hw)
      apply mem_union_left
      by_cases z : M u v = 0
      · have ne : M v u ≠ 0 := by simpa [K,z,e] using nz
        exact mem_union_right _ (mem_image_of_mem Prod.swap
          (show (v,u) ∈ entries M from (mem_live _ _).mpr ne))
      exact mem_union_left _ ((mem_live _ _).mpr z)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      card_image_le
  intro S
  have eq (u v : V) : K u v * |bit S u - bit S v| =
      M u v * |bit S u - bit S v| + M v u * |bit S v - bit S u| := by
    by_cases e : u = v
    · simp [e]
    simp [K,e,add_mul,abs_sub_comm (bit S v)]
  change (∑ u, ∑ v, K u v * |bit S u - bit S v|) ≤ _
  simp only [eq,sum_add_distrib]
  rw [sum_comm (f := fun u v => M v u * |bit S v - bit S u|)]
  linarith [h.crosses S]

end Network
end GraphAlgorithms.Congestion
