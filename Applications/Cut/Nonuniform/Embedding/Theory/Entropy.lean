import Applications.Cut.Nonuniform.Embedding.Theory.Averages
import Mathlib.Analysis.Convex.Mul

noncomputable section
open Finset
namespace SC

private lemma jensen_mean {V : Type} {s : Finset V} (hs : s.Nonempty)
    (f : V → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    φ (mean s f) ≤ mean s (fun x => φ (f x)) := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h := hφ.map_centerMass_le (t := s) (w := fun _ => 1) (p := f)
    (fun _ _ => zero_le_one) (by simpa using hc) (fun _ _ => Set.mem_univ _)
  simpa [mean, centerMass, Function.comp_def, smul_eq_mul, inv_mul_eq_div] using h

private lemma jensen_exp_sq {V : Type} {s : Finset V} (hs : s.Nonempty)
    (f : V → ℝ) {c : ℝ} (hc : 0 < c) :
    Real.exp ((mean s f)^2 / c) - 1 ≤ mean s (fun x => Real.exp ((f x)^2 / c) - 1) := by
  have hsq := jensen_mean hs f (Even.convexOn_pow even_two)
  have hdiv : (mean s f)^2 / c ≤ mean s (fun x => (f x)^2 / c) := by
    refine (div_le_div_of_nonneg_right hsq hc.le).trans_eq ?_
    unfold mean
    rw [← sum_div, div_right_comm]
  have hφ : ConvexOn ℝ Set.univ (fun x => Real.exp x - 1) :=
    convexOn_exp.add_const (-1)
  exact (sub_le_sub (Real.exp_monotone hdiv) (le_refl (1 : ℝ))).trans
    (jensen_mean hs (fun x => (f x)^2 / c) hφ)

/-- Retaining zeros throughout the inner set keeps the normalization by the full
cardinality of the averaging set. -/
private lemma core_bound {V : Type} [DecidableEq V] {I S O : Finset V}
    (hi : I.Nonempty) (his : I ⊆ S) (hso : S ⊆ O) (g : V → ℝ) {c : ℝ} (hc : 0 < c) :
    Real.exp ((mean S g - mean I g)^2 / c) - 1 ≤
      (∑ w ∈ O \ I, (Real.exp ((g w - mean I g)^2 / c) - 1)) / I.card := by
  have hic : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hsc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hi.mono his))
  let y (w : V) := g w - mean I g
  let f (w : V) := if w ∈ I then 0 else y w
  have hreduce (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
      ∑ w ∈ S, φ (f w) = ∑ w ∈ S \ I, φ (y w) := by
    rw [← sum_sdiff his, sum_eq_zero (s := I) (f := fun w => φ (f w))
      (fun w hw => by simp [f, hw, hφ]), add_zero]
    exact sum_congr rfl (fun w hw => by simp [f, (mem_sdiff.mp hw).2])
  have hsum : ∑ w ∈ I, y w = 0 := by
    simp only [y, mean, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hic.ne', sub_self]
  have hmean : mean S f = mean S g - mean I g := by
    have h : ∑ w ∈ S, f w = ∑ w ∈ S \ I, y w := hreduce id rfl
    rw [mean, h, sum_sdiff_eq_sub his, hsum, sub_zero]
    simp only [y, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hsc.ne', mean]
  rw [← hmean]
  refine (jensen_exp_sq (hi.mono his) f hc).trans ?_
  rw [mean, hreduce (fun x => Real.exp (x^2 / c) - 1) (by simp)]
  have hnonneg (w : V) : 0 ≤ Real.exp ((y w)^2 / c) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  exact div_le_div₀ (sum_nonneg (fun w _ => hnonneg w))
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hso (Subset.refl I))
      (fun w _ _ => hnonneg w)) hic (Nat.cast_le.mpr (card_le_card his))

private lemma av_div_const {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    av (fun ε => f ε / c) = av f / c := by
  unfold av RAMLib.Random.mean
  rw [← sum_div, div_right_comm]

/-- An exponential moment bound on centered observations controls the maximum of
the averaged deviations by the logarithmic growth from the inner to the outer set. -/
theorem entropy {V Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq V]
    (I O Z : Finset V) (hi : I.Nonempty) (hz : Z.Nonempty)
    (S : V → Finset V) (hs : ∀ z ∈ Z, I ⊆ S z ∧ S z ⊆ O)
    (G : Ω → V → ℝ) (r : ℝ) (hr : 0 < r)
    (hmg : ∀ w ∈ O, av (fun ε => Real.exp ((G ε w - mean I (G ε))^2 / (56*r))) ≤ 2) :
    av (fun ε => (Z.sup' hz (fun z => |mean (S z) (G ε) - mean I (G ε)|))^2) ≤
      56*r*Real.log ((O.card : ℝ) / (I.card : ℝ)) := by
  let c := 56*r
  have hc : 0 < c := by unfold c; positivity
  have hio : I ⊆ O := by
    obtain ⟨z, hz'⟩ := hz
    exact (hs z hz').1.trans (hs z hz').2
  have hic : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hoc : 0 < (O.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hi.mono hio))
  let u (ε : Ω) := (Z.sup' hz (fun z => |mean (S z) (G ε) - mean I (G ε)|))^2
  let p (ε : Ω) (w : V) := Real.exp ((G ε w - mean I (G ε))^2 / c) - 1
  have hpoint (ε : Ω) :
      Real.exp (u ε / c) - 1 ≤ (∑ w ∈ O \ I, p ε w) / I.card := by
    obtain ⟨z, hz', hmax⟩ :=
      exists_mem_eq_sup' hz (fun z => |mean (S z) (G ε) - mean I (G ε)|)
    unfold u
    rw [hmax, sq_abs]
    exact core_bound hi (hs z hz').1 (hs z hz').2 (G ε) hc
  have hsum : ∑ w ∈ O \ I, av (fun ε => p ε w) ≤ (O.card : ℝ) - I.card := by
    calc
      _ ≤ ∑ _w ∈ O \ I, (1 : ℝ) := by
        refine sum_le_sum ?_
        intro w hw
        unfold p
        rw [av_sub, av_const]
        exact (sub_le_sub (hmg w (mem_sdiff.mp hw).1) (le_refl (1 : ℝ))).trans
          (by norm_num)
      _ = _ := by simp [card_sdiff_of_subset hio, Nat.cast_sub (card_le_card hio)]
  have hexp : Real.exp (av u / c) ≤ av (fun ε => Real.exp (u ε / c)) := by
    rw [← av_div_const]
    simpa only [av, RAMLib.Random.mean, mean, card_univ] using
      jensen_mean univ_nonempty (fun ε => u ε / c) convexOn_exp
  have hbound := av_mono hpoint
  rw [av_sub, av_const, av_div_const, av_sum] at hbound
  apply (div_le_iff₀' hc).mp
  apply (Real.le_log_iff_exp_le (div_pos hoc hic)).mpr
  refine hexp.trans ?_
  have h := hbound.trans (div_le_div_of_nonneg_right hsum hic.le)
  rw [sub_div, div_self hic.ne'] at h
  exact (sub_le_sub_iff_right (1 : ℝ)).mp h

end SC
