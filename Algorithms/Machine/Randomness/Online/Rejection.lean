module
public import Algorithms.Machine.Randomness.Online.Tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rejection from a uniform proposal. A finite allowance controls only
the deadline. Exact and expected-cost tests follow the unbounded loop. -/
@[expose] public section
namespace RAMLib.Online.Budget
open Cslib Random Finset
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x y : σ}
    {v : Score α} {H B u d U : ℕ} {A C δ : ℝ}

theorem tick (e : step x = .next y) (h : Budget step v y H B (u+1) A) :
    Budget step v x (H+1) B u (v.pay 1 0+A) := by
  apply ofBound (n := 1) (fun d t => (h.late d t).trans (le_add_of_nonneg_left (v.pay_nn ..)))
  refine ⟨add_nonneg (v.pay_nn ..) h.nonneg,?_⟩
  intro t ht test
  cases t with
  | zero =>
    have no : v.deadline = false := Bool.eq_false_iff.mpr fun hd => by have := test hd; omega
    rw [v.zero no]
    exact add_nonneg (v.pay_nn ..) h.nonneg
  | succ t =>
    rw [v.next e]
    exact add_le_add le_rfl (h.run.le t (by omega) (fun hd => by have := test hd; omega))

theorem reserve (h : Budget step v x H B u A) {k a : ℕ}
    (clock : k ≤ H) (time : v.deadline = true → a ≤ u) :
    Budget step v x k B a A := by
  refine ⟨⟨h.nonneg,fun t ht test => h.run.le t (ht.trans clock)
    (fun hd => by have := time hd; have := test hd; omega)⟩,?_⟩
  exact fun hd lt => h.late hd (lt.trans_le (time hd))

def conditional (S : Finset (Fin d)) (f : Fin d → ℝ) := (∑ i ∈ S, f i) / S.card

theorem half_mean {S : Finset (Fin d)} (pos : 0 < d) (many : d ≤ 2*S.card)
    (f : Fin d → ℝ) (extra : 0 ≤ A) :
    mean (fun i => if i ∈ S then f i else conditional S f + A) ≤
      conditional S f + A / 2 := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have bound : 0 < (d:ℝ) := by positivity
  have half : ((univ \ S).card : ℝ) ≤ (d:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (univ \ S).card * 2 ≤ d by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)
  rw [mean,Fintype.card_fin,div_le_iff₀ bound,← sum_sdiff (subset_univ S)]
  have eq : (∑ i ∈ S, f i) = S.card * conditional S f :=
    (mul_div_cancel₀ _ hs.ne').symm
  let g (i : Fin d) := if i ∈ S then f i else conditional S f + A
  have eq₁ : (∑ i ∈ S, g i) = ∑ i ∈ S, f i := sum_congr rfl fun i hi => ite_eq_left hi
  have eq₂ : (∑ i ∈ univ \ S, g i) = ∑ _ ∈ univ \ S, (conditional S f + A) :=
    sum_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [eq₁,eq₂,sum_const,nsmul_eq_mul,eq]
  have size : (S.card : ℝ) + (univ \ S).card = d := by
    exact_mod_cast (show S.card+(univ \ S).card = d by
      rw [add_comm,card_sdiff_add_card_eq_card (subset_univ S),card_univ,Fintype.card_fin])
  nlinarith only [congrArg (· * conditional S f) size,mul_le_mul_of_nonneg_right half extra]

/-- One round pays a fixed fee and either accepts or restarts in the
same invariant with one less unit of horizon. Conditional distributions
and costs may depend on everything that happened before this call. -/
theorem retry {S : Finset (Fin d)} (pos : 0 < d) (many : d ≤ 2*S.card)
    (P : σ → Prop) (start : P x) (f : Fin d → ℝ) (nn : ∀ i ∈ S, 0 ≤ f i)
    (fee : 0 ≤ C) (l : ℕ)
    (behind : v.deadline = true → B < u+l*U → 1 ≤ conditional S f)
    (positive : 0 < U)
    (attempt : ∀ h < H, ∀ a, (v.deadline = true → a+U ≤ u+l*U) →
      ∀ y, P y → ∀ r : ℝ,
      (∀ z, P z → Budget step v z h B (a+U) r) →
      Budget step v y (h+1) B a
        (mean (fun i => if i ∈ S then f i else r) + C)) :
    Budget step v x H B u (conditional S f + 2*C + (1/2:ℝ)^l*v.risk) := by
  have base : 0 ≤ conditional S f := div_nonneg (sum_nonneg nn) (Nat.cast_nonneg _)
  have risk := v.risk_nn
  suffices ∀ h ≤ H, ∀ a b, (v.deadline = true → a+b*U ≤ u+l*U) →
      ∀ y, P y → Budget step v y h B a (conditional S f + 2*C + (1/2:ℝ)^b*v.risk) from
    this H le_rfl u l (fun _ => le_rfl) x start
  intro h
  induction h with
  | zero =>
    intro _ a b time y hy
    by_cases hard : v.deadline = true
    · have late : B ≤ a → 1 ≤ conditional S f + 2*C + (1/2:ℝ)^b*v.risk := by
        intro lt
        by_cases hb : b = 0
        · rw [hb,pow_zero,one_mul,Score.risk,ite_eq_left hard]
          linarith
        have le := behind hard (by have := time hard; have := Nat.le_mul_of_pos_left U (Nat.pos_of_ne_zero hb); omega)
        linarith [show 0 ≤ (1/2:ℝ)^b*v.risk by positivity]
      refine ⟨⟨by positivity,fun t ht d => (v.small hard t y).trans (late (by have := d hard; omega))⟩,
        fun _ lt => late lt.le⟩
    exact ⟨(Bound.empty (Bool.eq_false_iff.mpr hard)).mono le_rfl le_rfl (by positivity),
      fun d => (hard d).elim⟩
  | succ h ih =>
    intro hh a b time y hy
    by_cases stop : v.deadline = true ∧ b = 0
    · have le : 1 ≤ conditional S f + 2*C + (1/2:ℝ)^b*v.risk := by
        rw [stop.2,pow_zero,one_mul,Score.risk,ite_eq_left stop.1]
        linarith
      exact ⟨(Bound.late stop.1).mono le_rfl le_rfl le,fun _ _ => le⟩
    have free (hd : v.deadline = true) : 0 < b := Nat.pos_of_ne_zero fun hb => stop ⟨hd,hb⟩
    have room (hd : v.deadline = true) : a+U+(b-1)*U ≤ u+l*U := by
      rw [add_assoc,add_comm U,← Nat.succ_mul,show (b-1).succ = b by have := free hd; omega]
      exact time hd
    let e := 2*C + (1/2:ℝ)^(b-1)*v.risk
    have result := attempt h hh a (fun hd => le_trans (Nat.le_add_right _ _) (room hd)) y hy
      (conditional S f + e) (fun z hz => by
        rw [show conditional S f + e = conditional S f + 2*C + (1/2:ℝ)^(b-1)*v.risk by
          unfold e; ring]
        exact ih (by omega) _ _ room z hz)
    refine result.mono le_rfl ((add_le_add (half_mean pos many f (show 0 ≤ e by unfold e; positivity))
      le_rfl).trans ?_)
    unfold e
    cases b with
    | zero =>
      have no : v.deadline = false := Bool.eq_false_iff.mpr fun h => stop ⟨h,rfl⟩
      simp only [Score.risk,no]
      norm_num; linarith
    | succ b => rw [pow_succ,Nat.succ_sub_one]; exact le_of_eq (by ring)

end
end RAMLib.Online.Budget
