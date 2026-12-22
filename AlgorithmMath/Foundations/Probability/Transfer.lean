module

public import AlgorithmMath.Foundations.Probability.Finite
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bounds on common probability mass compose across products.
This controls every test in [0,1], including a continuation after seeing
the sample. Neither the size of the transcript nor its set of possible
values enters the error bound. -/
@[expose] public section
namespace RAMLib.Random
open Finset
noncomputable section

variable {α β γ δ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq β] [DecidableEq δ]

structure Covers (g : α → β) (p : β → ℝ) (ε : ℝ) : Prop where
  common : ∃ c : β → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≤ mass g i) ∧
    (∀ i, c i ≤ p i) ∧ 1 - ε ≤ ∑ i, c i

namespace Covers

variable {g : α → β} {p : β → ℝ} {ε η : ℝ}

theorem of_loss (he : 0 ≤ ε) (sum : ∑ i, p i = 1) (nn : ∀ i, 0 ≤ p i)
    (loss : ∀ i, p i ≤ mass g i + ε) :
    Covers g p (Fintype.card β * ε) := by
  refine ⟨fun i => min (mass g i) (p i),fun i => le_min (mass_nonneg g i) (nn i),
    fun _ => min_le_left ..,fun _ => min_le_right ..,?_⟩
  have h : 1 ≤ ∑ i, (min (mass g i) (p i) + ε) := by
    rw [← sum]
    refine sum_le_sum fun i _ => ?_
    rw [← min_add_add_right]
    exact le_min (loss i) (le_add_of_nonneg_right he)
  simpa [sum_add_distrib,sub_le_iff_le_add] using h

theorem test [Nonempty α] (h : Covers g p ε) (f : β → ℝ)
    (lo : ∀ b, 0 ≤ f b) (hi : ∀ b, f b ≤ 1) :
    mean (fun a => f (g a)) ≤ (∑ i, p i * f i) + ε := by
  obtain ⟨c,_,left,right,good⟩ := h.common
  rw [mean_map]
  have hle : ∑ i, mass g i * f i ≤ ∑ i, (p i * f i + (mass g i - c i)) := by
    refine sum_le_sum fun i _ => ?_
    have := mul_le_of_le_one_right (sub_nonneg.mpr (left i)) (hi i)
    linarith [mul_le_mul_of_nonneg_right (right i) (lo i)]
  rw [sum_add_distrib,sum_sub_distrib,mass_sum] at hle
  linarith

private theorem join {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ea : 1 - ε ≤ a)
    (eb : 1 - η ≤ b) (e : 0 ≤ ε) (z : 0 ≤ η) : 1 - (ε+η) ≤ a*b := by
  by_cases i : ε ≤ 1
  · by_cases j : η ≤ 1
    · nlinarith [mul_le_mul ea eb (by linarith : 0 ≤ 1 - η) ha]
    exact (show 1-(ε+η) ≤ 0 by linarith).trans (mul_nonneg ha hb)
  exact (show 1-(ε+η) ≤ 0 by linarith).trans (mul_nonneg ha hb)

theorem pair {h : γ → δ} {q : δ → ℝ} (hg : Covers g p ε) (hh : Covers h q η)
    (he : 0 ≤ ε) (hz : 0 ≤ η) :
    Covers (fun x : α × γ => (g x.1,h x.2)) (fun i => p i.1*q i.2) (ε+η) := by
  obtain ⟨c,cn,cl,cr,cs⟩ := hg.common
  obtain ⟨d,dn,dl,dr,ds⟩ := hh.common
  refine ⟨fun i => c i.1*d i.2,fun _ => mul_nonneg (cn _) (dn _),?_,?_,?_⟩
  · rintro ⟨i,j⟩
    rw [mass_pair]
    exact mul_le_mul (cl i) (dl j) (dn j) (mass_nonneg _ _)
  · exact fun i => mul_le_mul (cr _) (dr _) (dn _) ((cn _).trans (cr _))
  simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]
  exact join (sum_nonneg fun _ _ => cn _) (sum_nonneg fun _ _ => dn _) cs ds he hz

theorem batch {d : ℕ} (hg : Covers g p ε) (he : 0 ≤ ε) :
    Covers (fun x : Fin d → α => g ∘ x) (fun t => ∏ i, p (t i)) (d*ε) := by
  obtain ⟨c,cn,cl,cr,cs⟩ := hg.common
  refine ⟨fun t => ∏ i, c (t i),fun _ => prod_nonneg fun _ _ => cn _,?_,?_,?_⟩
  · intro t
    rw [mass_pi]
    exact prod_le_prod₀ (fun _ _ => cn _) (fun _ _ => cl _)
  · exact fun _ => prod_le_prod₀ (fun _ _ => cn _) (fun _ _ => cr _)
  rw [← Fintype.prod_sum (fun (_ : Fin d) i => c i),prod_const,card_univ,Fintype.card_fin]
  have nn := sum_nonneg (s := univ) fun i _ => cn i
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact join (pow_nonneg nn _) nn ih cs (by positivity) he

end Covers
end
end RAMLib.Random
