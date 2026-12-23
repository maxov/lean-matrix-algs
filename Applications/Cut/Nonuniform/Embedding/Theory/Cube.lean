import Applications.Cut.Nonuniform.Embedding.Theory.Averages

/-! An antipodal estimate on the discrete cube and its application to the
midpoint of the extreme projections of a finite set. -/

noncomputable section

open Finset

namespace SC

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem toggle_insert (t : Finset I) (i : I) (hi : i ∉ t) (ε : I → Bool) :
    toggle (insert i t) ε = toggle t (toggle {i} ε) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [toggle, hi]
  · simp [toggle, hji]

omit [Fintype I] in
private theorem toggle_comm (s t : Finset I) (ε : I → Bool) :
    toggle s (toggle t ε) = toggle t (toggle s ε) := by
  funext j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [toggle, hs, ht]

private def jump (f : (I → Bool) → ℝ) (t : Finset I) : ℝ :=
  ∑ ε, (f ε - f (toggle t ε)) ^ 2

/-- Two squared diagonals of a quadrilateral are bounded by its four squared
sides. The difference is the square of the alternating sum. -/
private theorem square_ineq (a b c d : ℝ) :
    (a - d)^2 + (b - c)^2 ≤ ((a - b)^2 + (c - d)^2) + ((a - c)^2 + (b - d)^2) := by
  nlinarith [sq_nonneg (a - b - c + d)]

private theorem jump_insert (f : (I → Bool) → ℝ) (t : Finset I) (i : I) (hi : i ∉ t) :
    jump f (insert i t) ≤ jump f {i} + jump f t := by
  let D (s : Finset I) (ε : I → Bool) := (f ε - f (toggle s ε)) ^ 2
  have h (ε : I → Bool) :
      D (insert i t) ε + D (insert i t) (toggle {i} ε) ≤
      (D {i} ε + D {i} (toggle t ε)) + (D t ε + D t (toggle {i} ε)) := by
    simp only [D, toggle_insert t i hi, toggle_twice, toggle_comm {i} t]
    exact square_ineq _ _ _ _
  have hsum := sum_le_sum (s := univ) (fun ε _ => h ε)
  simp only [sum_add_distrib, sum_toggle] at hsum
  change (∑ ε, D (insert i t) ε) ≤ (∑ ε, D {i} ε) + (∑ ε, D t ε)
  linarith only [hsum]

private theorem jump_le_sum (f : (I → Bool) → ℝ) (t : Finset I) :
    jump f t ≤ ∑ i ∈ t, jump f {i} := by
  induction t using Finset.induction_on with
  | empty =>
    have h (ε : I → Bool) : toggle ∅ ε = ε := by funext i; simp [toggle]
    simp [jump, h]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (jump_insert f t i hi).trans (add_le_add_right ih _)

private theorem proj_toggle_one_sq (v : I → ℝ) (ε : I → Bool) (i : I) :
    (proj v ε - proj v (toggle {i} ε))^2 = 4 * (v i)^2 := by
  unfold proj
  rw [← sum_sub_distrib, sum_eq_single i]
  · cases he : ε i <;> simp [sg, toggle, he] <;> ring
  · intro j _ hji
    simp [toggle, hji]
  · simp

private theorem proj_toggle_all (v : I → ℝ) (ε : I → Bool) :
    proj v (toggle univ ε) = -proj v ε := by
  unfold proj
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases he : ε i <;> simp [sg, toggle, he]

variable {V : Type}

private theorem sup_toggle_all (s : Finset V) (hs : s.Nonempty)
    (v : V → I → ℝ) (ε : I → Bool) :
    s.sup' hs (fun z => proj (v z) (toggle univ ε)) =
      -s.inf' hs (fun z => proj (v z) ε) := by
  simp only [proj_toggle_all]
  refine le_antisymm (sup'_le hs _ (fun z hz => neg_le_neg (inf'_le _ hz))) ?_
  obtain ⟨z, hz, he⟩ := exists_mem_eq_inf' hs (fun z => proj (v z) ε)
  rw [he]
  exact le_sup' (fun z => -proj (v z) ε) hz

/-- On an edge of the cube, use the maximizing vector at the higher endpoint.
The same vector at a given endpoint works for every incident edge. -/
private theorem jump_one_le (f : (I → Bool) → ℝ) (w : (I → Bool) → I → ℝ)
    (hw : ∀ ε, f ε = proj (w ε) ε) (hf : ∀ ε δ, proj (w ε) δ ≤ f δ) (i : I) :
    jump f {i} ≤ 8 * ∑ ε, (w ε i)^2 := by
  have up (ε : I → Bool) (h : f (toggle {i} ε) ≤ f ε) :
      (f ε - f (toggle {i} ε))^2 ≤ 4 * (w ε i)^2 := by
    rw [← proj_toggle_one_sq (w ε) ε i]
    have hdiff : f ε - f (toggle {i} ε) ≤ proj (w ε) ε - proj (w ε) (toggle {i} ε) :=
      sub_le_sub (hw ε).le (hf ε _)
    exact (sq_le_sq₀ (sub_nonneg.mpr h) ((sub_nonneg.mpr h).trans hdiff)).mpr hdiff
  let b (ε : I → Bool) := (w ε i)^2
  calc
    jump f {i} ≤ ∑ ε, (4 * b ε + 4 * b (toggle {i} ε)) := by
      apply sum_le_sum
      intro ε _
      rcases le_total (f (toggle {i} ε)) (f ε) with h | h
      · exact (up ε h).trans (le_add_of_nonneg_right (by unfold b; positivity))
      · have h' := up (toggle {i} ε) (by rw [toggle_twice]; exact h)
        rw [toggle_twice, sub_sq_comm] at h'
        exact h'.trans (le_add_of_nonneg_left (by unfold b; positivity))
    _ = 8 * ∑ ε, (w ε i)^2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_toggle]
      change 4 * (∑ ε, b ε) + 4 * (∑ ε, b ε) = 8 * ∑ ε, b ε
      ring

private theorem jump_sup_le (s : Finset V) (hs : s.Nonempty)
    (v : V → I → ℝ) (r : ℝ) (hv : ∀ z ∈ s, energy (v z) ≤ 6*r) :
    jump (fun ε => s.sup' hs (fun z => proj (v z) ε)) univ ≤
      48 * r * (Fintype.card (I → Bool) : ℝ) := by
  let f (ε : I → Bool) := s.sup' hs (fun z => proj (v z) ε)
  choose z hz hm using fun ε : I → Bool => exists_mem_eq_sup' hs (fun z => proj (v z) ε)
  let w (ε : I → Bool) := v (z ε)
  have hf (ε δ : I → Bool) : proj (w ε) δ ≤ f δ :=
    le_sup' (fun z => proj (v z) δ) (hz ε)
  calc
    jump f univ ≤ ∑ i, jump f {i} := jump_le_sum f _
    _ ≤ ∑ i, 8 * ∑ ε, (w ε i)^2 := sum_le_sum (fun i _ => jump_one_le f w hm hf i)
    _ = 8 * ∑ ε, energy (w ε) := by rw [← mul_sum, sum_comm]; rfl
    _ ≤ 8 * ∑ _ε : I → Bool, 6*r :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun ε _ => hv _ (hz ε))) (by norm_num)
    _ = 48 * r * (Fintype.card (I → Bool) : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring

/-- The mean squared midpoint of the projection range is dimension free. -/
theorem mid_error {I V : Type} [Fintype I] [DecidableEq I] (s : Finset V) (hs : s.Nonempty)
    (v : V → I → ℝ) (r : ℝ) (hr : 0 < r) (hv : ∀ z ∈ s, energy (v z) ≤ 6*r) :
    av (fun ε => ((s.sup' hs (fun z => proj (v z) ε) +
      s.inf' hs (fun z => proj (v z) ε)) / 2)^2) ≤ 12*r := by
  have h := jump_sup_le s hs v r hv
  simp only [jump, sup_toggle_all, sub_neg_eq_add] at h
  unfold av RAMLib.Random.mean
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  simp only [div_pow, ← sum_div]
  linarith only [h]

end SC

/-! The same cube inequality proves sharpness of the Euclidean embedding. -/
namespace SC
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def hamming (x y : I → Bool) : ℝ := ∑ i, if x i = y i then (0:ℝ) else 1

def vertex (x : I → Bool) (i : I) : ℝ := if x i then 1 else 0

omit [DecidableEq I] in
theorem hamming_valid : Valid (hamming (I := I)) where
  self x := by simp [hamming]
  symm x y := by simp only [hamming, eq_comm]
  tri x y z := by
    unfold hamming
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    cases x i <;> cases y i <;> cases z i <;> norm_num
  nonneg x y := sum_nonneg fun i _ => by split <;> norm_num

omit [DecidableEq I] in
theorem hamming_energy (x y : I → Bool) : energy (vertex x - vertex y) = hamming x y := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, vertex]
  cases x i <;> cases y i <;> norm_num

/-- Enflo's inequality by repeated use of the quadrilateral inequality. -/
private theorem vector_jumps (f : (I → Bool) → J → ℝ) :
    (∑ x, energy (f x - f (toggle univ x))) ≤
      ∑ i : I, ∑ x, energy (f x - f (toggle {i} x)) := by
  let g (j : J) (x : I → Bool) := f x j
  have he (t : Finset I) : (∑ x, energy (f x - f (toggle t x))) =
      ∑ j, jump (g j) t := by
    simp only [energy, Pi.sub_apply, jump, g]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm (f := fun i j => jump (g j) {i})]
  exact sum_le_sum fun j _ => jump_le_sum (g j) _

/-- For noncontracting maps of the Hamming cube into Euclidean space,
the Lipschitz constant is at least the square root of the dimension. -/
theorem cube_sharpness (f : (I → Bool) → J → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (lo : ∀ x y, hamming x y ≤ Real.sqrt (energy (f x - f y)))
    (hi : ∀ x y, Real.sqrt (energy (f x - f y)) ≤ L * hamming x y) :
    Real.sqrt (Fintype.card I : ℝ) ≤ L := by
  let k : ℝ := Fintype.card I
  let N : ℝ := Fintype.card (I → Bool)
  have hn : 0 < N := by unfold N; positivity
  have hd (x : I → Bool) : k^2 ≤ energy (f x - f (toggle univ x)) := by
    have hx : hamming x (toggle univ x) = k := by
      have ha (i : I) : x i ≠ toggle univ x i := by cases he : x i <;> simp [toggle, he]
      simp [hamming, ha, k]
    have h := lo x (toggle univ x)
    rw [hx] at h
    have ep : 0 ≤ energy (f x - f (toggle univ x)) := sum_nonneg fun _ _ => sq_nonneg _
    exact (pow_le_pow_left₀ (by unfold k; positivity) h 2).trans_eq (Real.sq_sqrt ep)
  have hs (i : I) (x : I → Bool) : energy (f x - f (toggle {i} x)) ≤ L^2 := by
    have hx : hamming x (toggle {i} x) = 1 := by
      unfold hamming
      rw [sum_eq_single i]
      · cases he : x i <;> simp [toggle, he]
      · intro j _ hji
        simp [toggle, hji]
      · simp
    have h := hi x (toggle {i} x)
    rw [hx, mul_one] at h
    exact (Real.sqrt_le_left hl).mp h
  have hb : N * k^2 ≤ k * (N * L^2) := by
    have h := (sum_le_sum (s := univ) (fun x _ => hd x)).trans ((vector_jumps f).trans
      (sum_le_sum fun i _ => sum_le_sum fun x _ => hs i x))
    simpa only [sum_const, card_univ, nsmul_eq_mul, k, N] using h
  apply (Real.sqrt_le_left hl).mpr
  change k ≤ L^2
  rcases (show 0 ≤ k by unfold k; positivity).eq_or_lt with hz|hp
  · rw [← hz]; exact sq_nonneg _
  · apply (mul_le_mul_iff_right₀ (mul_pos hn hp)).mp
    linarith only [hb]

end SC

namespace SC
variable {I : Type} [Fintype I]

/-- Rescaling the natural embedding attains this distortion. -/
theorem cube_attains :
    ∃ f : (I → Bool) → I → ℝ, ∀ x y, hamming x y ≤ Real.sqrt (energy (f x - f y)) ∧
      Real.sqrt (energy (f x - f y)) ≤ Real.sqrt (Fintype.card I : ℝ) * hamming x y := by
  let k : ℝ := Fintype.card I
  let f := fun (x : I → Bool) (i : I) => Real.sqrt k * vertex x i
  refine ⟨f, fun x y => ?_⟩
  have hk : 0 ≤ k := by unfold k; positivity
  have he : energy (f x - f y) = k * hamming x y := by
    rw [← hamming_energy]
    simp only [energy, f, Pi.sub_apply, ← mul_sub, mul_pow, Real.sq_sqrt hk, mul_sum]
  have hp := hamming_valid.nonneg x y
  have hb : hamming x y ≤ k := by
    calc
      hamming x y ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => by split <;> norm_num
      _ = k := by simp [k]
  rw [he]
  refine ⟨Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right hb hp), ?_⟩
  apply (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hp)).mpr
  rw [mul_pow, Real.sq_sqrt hk]
  apply mul_le_mul_of_nonneg_left _ hk
  by_cases h : x = y
  · rw [h, hamming_valid.self]; norm_num
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : 1 ≤ hamming x y := by
    have hc (j : I) : 0 ≤ (if x j = y j then (0:ℝ) else 1) := by split <;> norm_num
    simpa only [hamming,ite_eq_right hi] using single_le_sum (s := univ) (fun j _ => hc j) (mem_univ i)
  rw [sq]
  exact le_mul_of_one_le_right hp h1

end SC
