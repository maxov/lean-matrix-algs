import Algorithms.Cut.Nonuniform.Embedding.Theory.Averages

/-!
Passing from scalar sign inequalities to smoothing on a finite metric.
All averages here are finite uniform averages.
-/
noncomputable section
open Finset
namespace SC

variable {I V Ω : Type} [Fintype I]

theorem mean_sq_le {α : Type} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    mean s f ^ 2 ≤ mean s (fun z => (f z)^2) := by
  have hp : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  unfold mean
  field_simp
  linarith only [h]

theorem av_sq_le [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    av f ^ 2 ≤ av (fun z => (f z)^2) := by
  simpa only [mean, card_univ, av] using mean_sq_le univ_nonempty f

theorem av_bound [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c : ℝ}
    (h : ∀ w, f w ≤ c) : av f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const c)

theorem av_comm [Fintype Ω] {B : Type} [Fintype B] (f : Ω → B → ℝ) :
    av (fun w => av (f w)) = av (fun b => av (fun w => f w b)) := by
  unfold av
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]

def bary (s : Finset V) (v : V → I → ℝ) : I → ℝ :=
  fun i => mean s (fun x => v x i)

theorem proj_bary (s : Finset V) (v : V → I → ℝ) (ε : I → Bool) :
    proj (bary s v) ε = mean s (fun w => proj (v w) ε) := by
  unfold proj bary mean
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

theorem proj_sub (v w : I → ℝ) (ε : I → Bool) :
    proj (v - w) ε = proj v ε - proj w ε := by
  simp only [proj, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem energy_neg (v w : I → ℝ) :
    energy (v - w) = energy (w - v) := by
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem energy_bary {s : Finset V} (hs : s.Nonempty) (v : V → I → ℝ)
    (a : I → ℝ) (B : ℝ) (hv : ∀ w ∈ s, energy (v w - a) ≤ B) :
    energy (bary s v - a) ≤ B := by
  have hp : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have hb (i : I) : (bary s v - a) i = mean s (fun w => (v w - a) i) := by
    simp only [Pi.sub_apply, bary, mean, sum_sub_distrib, sum_const, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hp.ne']
  unfold energy
  simp_rw [hb]
  refine le_trans (sum_le_sum fun i _ => mean_sq_le hs (fun w => (v w - a) i)) ?_
  simp only [mean, ← sum_div]
  rw [sum_comm, div_le_iff₀ hp, mul_comm]
  simpa only [nsmul_eq_mul, energy] using sum_le_card_nsmul s (fun w => energy (v w - a)) B hv

theorem mid_translate (s : Finset V) (hs : s.Nonempty) (v : V → I → ℝ)
    (a : I → ℝ) (ε : I → Bool) :
    ((s.sup' hs (fun z => proj (v z) ε) + s.inf' hs (fun z => proj (v z) ε)) / 2
    - proj a ε) =
    ((s.sup' hs (fun z => proj (v z - a) ε) + s.inf' hs (fun z => proj (v z - a) ε)) / 2) := by
  simp only [proj_sub]
  simp only [sub_eq_add_neg]
  have ht : s.inf' hs (fun z => proj (v z) ε) + -proj a ε = s.inf' hs (fun z => proj (v z) ε + -proj a ε) :=
    Finset.sup'_add (G := OrderDual ℝ) s (fun z => proj (v z) ε) (-proj a ε) hs
  rw [← sup'_add, ← ht]
  ring

variable [Fintype V] {d : V → V → ℝ}
theorem in_ball (d : V → V → ℝ) (x y : V) (t : ℝ) : y ∈ ball d x t ↔ d x y ≤ t := by
  simp [ball]
theorem ball_ne (hd : Valid d) (x : V) {t : ℝ} (ht : 0 ≤ t) :
    (ball d x t).Nonempty := ⟨x, (in_ball _ _ _ _).mpr ((hd.self x).trans_le ht)⟩

def growth (d : V → V → ℝ) (x : V) (r : ℝ) :=
  Real.log (((ball d x (7*r)).card : ℝ) / ((ball d x r).card : ℝ))

structure AtScale [DecidableEq I] (d : V → V → ℝ) (v : V → I → ℝ)
    (r : ℝ) (H : V → (I → Bool) → ℝ) : Prop where
  error : ∀ x, av (fun ε => (H x ε - proj (v x) ε)^2) ≤ 12*r
  slow : ∀ x y, d x y ≤ r →
    r * av (fun ε => (H x ε - H y ε)^2) ≤ 896*(d x y)^2 * growth d x r

end SC
