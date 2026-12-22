import Algorithms.Foundations.Probability.Decay
import Algorithms.Graph.Congestion.Theory.Cluster

/-! Explicit depth bound and construction of the recursive trace. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {ps : List (V → V)} {φ T : ℝ} {D : ℕ}

theorem shrink_half {t : ℕ} (ht : 1 ≤ t) :
    (1-1/(36*(t:ℝ)))^(36*t) * 2 ≤ 1 := by
  simpa using SC.decay_half (36*t) (by omega)

theorem shrink_bits {t : ℕ} (ht : 1 ≤ t) (b : ℕ) (x : ℝ) (size : x < 2^b) :
    (1-1/(36*(t:ℝ)))^(36*t*b)*x < 1 := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 < 1-1/(36*(t:ℝ)) := sub_pos.mpr
    ((div_lt_one (by positivity : (0:ℝ) < 36*t)).mpr (by linarith))
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left size (by positivity))
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (shrink_half ht)

variable (G)

/-- The only remaining choice in the recursion is the cut-matching
outcome and a legal trimming answer for the current region. -/
def Round (P : V → V) (D : ℕ) (φ T : ℝ) : Prop :=
  ∀ A, G.BoundaryFlow P A (8*D) → 0 < G.weight P A →
    ∃ R B, G.CutMatchingAt P A R φ T 2 ∧ G.Trimmed P A R B φ (1/(4*2))

variable {G}

theorem round_of_cut_matching (hp : 0 < φ)
    (cm : ∀ A, G.BoundaryFlow (last id ps) A (8*D) → 0 < G.weight (last id ps) A →
      ∃ R, G.CutMatchingAt (last id ps) A R φ T 2) : G.Round (last id ps) D φ T := by
  intro A flow pos
  obtain ⟨R,h⟩ := cm A flow pos
  obtain ⟨B,tr⟩ := exists_trimmed flow h.subset (by positivity : (0:ℝ) < 1/(4*2)) hp
  exact ⟨R,B,h,tr⟩

theorem construct (round : G.Round P D φ T) (unit : ∀ e, 1 ≤ G.cap e)
    (ht : 2 ≤ T) (hp : 0 < φ) (small : φ ≤ 1/24) (room : 192*φ*D ≤ 1)
    {i n : ℕ} (count : i+n = D) {A : Finset V}
    (reach : G.Reach P A i φ) (size : (1-1/(36*2))^n * G.weight P A < 1) :
    ∃ Q xs, G.Cluster P φ T n A Q xs := by
  induction n generalizing i A with
  | zero =>
    have h := G.weight_gap unit P A
    rw [pow_zero,one_mul] at size
    exact ⟨_,_,.zero (h.resolve_right size.not_ge)⟩
  | succ n ih =>
    by_cases z : G.weight P A = 0
    · exact ⟨_,_,.zero z⟩
    have le : i ≤ D := by omega
    have r : 96*φ*i ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le)
        (show 0 ≤ 192*φ by positivity)
      linarith
    obtain ⟨R,B,cm,tr⟩ := round A (reach.flow r le) (lt_of_le_of_ne
      (G.weight_nonneg P A) (Ne.symm z))
    have recChild (C : Finset V) (sub : C ⊆ A)
        (eq : (G.induced A).incident C = (G.induced A).incident B)
        (red : G.reduced P A C 2) : ∃ Q xs, G.Cluster P φ T n C Q xs := by
      have bd := reach.child hp.le r sub (fun S => by rw [eq]; exact tr.sends.charge hp.le S)
      apply ih (by omega : i+1+n = D) bd
      rw [pow_succ,mul_assoc] at size
      have pos : 0 ≤ (1:ℝ)-1/(36*2) := sub_nonneg.mpr
        ((div_le_one (by linarith : (0:ℝ) < 36*2)).mpr (by linarith))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left red (pow_nonneg pos _)) size
    obtain ⟨shrink,rest⟩ := cm.progress ht tr hp small (by norm_num)
    obtain ⟨L,xs,l⟩ := recChild B tr.subset rfl shrink
    rcases rest with red | mix
    · obtain ⟨Q,ys,right⟩ := recChild (A \ B) sdiff_subset (G.incident_sdiff A B) red
      exact ⟨_,_,.both z cm tr shrink red l right⟩
    exact ⟨_,_,.finish z cm tr shrink mix l⟩

/-- One full level, with the price of every recursive call recorded by
the trace. D = 72b for b bits of total capacity, independently of t. -/
theorem recursive_step {t b : ℕ} (ht : 2 ≤ t) (unit : ∀ e, 1 ≤ G.cap e)
    (size : 2 * ∑ e, G.cap e < 2^b) (hp : 0 < φ) (small : φ ≤ 1/24)
    (D : ℕ) (depth : D = 36*2*b) (room : 192*φ*D ≤ 1)
    (round : G.Round P D φ t) :
    ∃ Q xs, G.Cluster P φ t D univ Q xs ∧
      G.Step (D * mixPrice φ t) (6*D) P Q ∧
      ∀ w : V → ℕ, (xs.map (fun C => ∑ v ∈ C, w v)).sum ≤ D * ∑ v, w v := by
  have init : G.Reach P univ 0 φ := by
    intro S
    simp [inside,incident,degree,label_eq]
  have total : G.weight P univ < 2^b := (G.degree_total_le _).trans_lt size
  have bound : (1-1/(36*(2:ℝ)))^D * G.weight P univ < 1 := by
    rw [depth]
    simpa using shrink_bits (t := 2) (by norm_num) b _ total
  have tpos : (2:ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨Q,xs,h⟩ := construct round unit tpos hp small room (zero_add D) init bound
  exact ⟨Q,xs,h,⟨h.mixes hp (by linarith),(h.output hp.le).transfer hp.le room⟩,h.work⟩

end GraphAlgorithms.Congestion.Network
