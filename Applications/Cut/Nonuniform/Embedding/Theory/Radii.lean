import Applications.Cut.Nonuniform.Embedding.Theory.Base

/-!
A discrete radius average. The mesh is chosen once from the distance table,
so the same family of balls works for every score function.
-/

noncomputable section
open Finset
namespace SC

/-- After translating the second sum, all but the two end segments compare
term by term. The end segments have length `k`. -/
private lemma sum_le_shift {m k : ℕ} (hk : k ≤ m) (f g : ℕ → ℝ) (A U : ℝ)
    (hfg : ∀ i, f i ≤ g (k + i))
    (hf : ∀ i < m, f i ≤ A + U) (hg : ∀ i < m, A - U ≤ g i) :
    (∑ i ∈ range m, f i) - (∑ i ∈ range m, g i) ≤ 2 * k * U := by
  have h₁ := sum_range_add f (m - k) k
  have h₂ := sum_range_add g k (m - k)
  rw [Nat.sub_add_cancel hk] at h₁
  rw [Nat.add_sub_of_le hk] at h₂
  have hc : (∑ i ∈ range (m - k), f i) ≤ ∑ i ∈ range (m - k), g (k + i) :=
    sum_le_sum fun i _ => hfg i
  have ht : (∑ i ∈ range k, f (m - k + i)) ≤ ∑ _i ∈ range k, (A + U) := by
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact hf _ (by omega)
  have hb : (∑ _i ∈ range k, (A - U)) ≤ ∑ i ∈ range k, g i :=
    sum_le_sum fun i hi => hg i ((mem_range.mp hi).trans_le hk)
  rw [sum_const, card_range, nsmul_eq_mul] at ht hb
  linarith only [h₁, h₂, hc, ht, hb]

variable {V : Type}

/-- Compare the maxima in one direction and the negated minima in the
other. Both quantities grow under inclusion. -/
private lemma midpoint_shift {m k : ℕ} (hk : k ≤ m) (S T : ℕ → Finset V)
    (hs : ∀ i, (S i).Nonempty) (ht : ∀ i, (T i).Nonempty)
    (hst : ∀ i, S i ⊆ T (k + i)) (hts : ∀ i, T i ⊆ S (k + i))
    (X : V → ℝ) (A U : ℝ)
    (hf : ∀ i < m, ∀ z ∈ S i, |X z - A| ≤ U)
    (hg : ∀ i < m, ∀ z ∈ T i, |X z - A| ≤ U) :
    (∑ i ∈ range m, ((S i).sup' (hs i) X + (S i).inf' (hs i) X) / 2) -
    (∑ i ∈ range m, ((T i).sup' (ht i) X + (T i).inf' (ht i) X) / 2) ≤ 2 * k * U := by
  have hmax := sum_le_shift hk (fun i => (S i).sup' (hs i) X)
    (fun i => (T i).sup' (ht i) X) A U (fun i => sup'_mono X (hst i) (hs i))
    (fun i hi => sup'_le _ _ (fun z hz => by linarith [(abs_le.mp (hf i hi z hz)).2]))
    (fun i hi => by
      obtain ⟨z, hz⟩ := ht i
      exact le_trans (by linarith [(abs_le.mp (hg i hi z hz)).1]) (le_sup' X hz))
  have hmin := sum_le_shift hk (fun i => -(T i).inf' (ht i) X)
    (fun i => -(S i).inf' (hs i) X) (-A) U
    (fun i => neg_le_neg (inf'_mono X (hts i) (ht i)))
    (fun i hi => by
      rw [neg_le]
      apply le_inf'
      intro z hz
      linarith [(abs_le.mp (hg i hi z hz)).1])
    (fun i hi => by
      obtain ⟨z, hz⟩ := hs i
      exact le_trans (by linarith [(abs_le.mp (hf i hi z hz)).2]) (neg_le_neg (inf'_le X hz)))
  simp only [sum_neg_distrib] at hmin
  simp only [← sum_div, sum_add_distrib]
  linarith only [hmax, hmin]

/-- Collapse repeated balls to a single term weighted by their frequency. -/
theorem grid_compress [DecidableEq V] {m : ℕ} (S : Fin m → Finset V) (f : Finset V → ℝ) :
    av (fun i => f (S i)) =
      ∑ B ∈ univ.image S, ((univ.filter fun i => S i = B).card : ℝ) / m * f B := by
  have h : ∀ i ∈ univ, S i ∈ univ.image S := fun i hi => mem_image_of_mem S hi
  unfold av RAMLib.Random.mean
  rw [← sum_fiberwise_of_maps_to' h f, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

variable [Fintype V]

/-- The ceiling construction chooses an admissible mesh both for real
distances and for rational inputs. Zero distances do not constrain the step. -/
theorem grid_resolution {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] (d : V → V → K) (r : K) :
    let m := univ.sup (fun p : V × V => ⌈r / d p.1 p.2⌉₊) + 1
    ∀ x y, 0 < d x y → r / m ≤ d x y := by
  intro m x y hxy
  have hm : 0 < m := Nat.succ_pos _
  have hm' : (0 : K) < m := by exact_mod_cast hm
  have hn : ⌈r / d x y⌉₊ ≤ m :=
    (le_sup (s := univ) (f := fun p : V × V => ⌈r / d p.1 p.2⌉₊)
      (mem_univ (x, y))).trans (Nat.le_succ _)
  have h : r / d x y ≤ (m : K) := Nat.ceil_le.mp hn
  rw [div_le_iff₀ hm', mul_comm]
  exact (div_le_iff₀ hxy).mp h

/-- Moving by distance `h` costs at most twice that distance on the grid. -/
private lemma grid_shift {m : ℕ} {δ r h : ℝ} (hδ : 0 < δ) (hmδ : (m : ℝ) * δ = r)
    (h₀ : 0 ≤ h) (hh : h ≤ r) (hmin : 0 < h → δ ≤ h) :
    ∃ k : ℕ, k ≤ m ∧ h ≤ (k : ℝ) * δ ∧ (k : ℝ) * δ ≤ 2 * h := by
  refine ⟨⌈h / δ⌉₊, Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr (by rwa [hmδ])),
    (div_le_iff₀ hδ).mp (Nat.le_ceil _), ?_⟩
  rcases h₀.eq_or_lt with heq | hpos
  · simp [← heq]
  have hu : (⌈h / δ⌉₊ : ℝ) ≤ (2 * h) / δ := by
    have h₁ : (1 : ℝ) ≤ h / δ := (le_div_iff₀ hδ).mpr (by simpa using hmin hpos)
    have h₂ := Nat.ceil_lt_add_one (div_nonneg h₀ hδ.le)
    rw [mul_div_assoc]
    linarith only [h₁, h₂]
  exact (le_div_iff₀ hδ).mp hu

/-- A uniform average of midranges over radii in `[r, 2r)`.
The same grid controls every pair of centers at distance at most `r`,
and each center gives at most `Fintype.card V` distinct balls. -/
theorem radii_on_grid [DecidableEq V] {d : V → V → ℝ} (hd : Valid d) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (hmin : ∀ x y, 0 < d x y → r / m ≤ d x y) :
    ∃ (S : V → Fin m → Finset V) (hs : ∀ x i, (S x i).Nonempty),
      (∀ x i, S x i = ball d x (r + (i.val : ℝ) * (r / m))) ∧
      (∀ x, (univ.image (S x)).card ≤ Fintype.card V) ∧
      (∀ x i z, z ∈ S x i → d x z ≤ 2 * r) ∧
      ∀ (X : V → ℝ) (x y : V) (_h : d x y ≤ r) (A U : ℝ)
        (_u : ∀ z ∈ ball d x (3 * r), |X z - A| ≤ U),
        |av (fun i => ((S x i).sup' (hs x i) X + (S x i).inf' (hs x i) X) / 2) -
         av (fun i => ((S y i).sup' (hs y i) X + (S y i).inf' (hs y i) X) / 2)| ≤
          4 * d x y * U / r := by
  let δ := r / (m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < δ := div_pos hr hm'
  have hmδ : (m : ℝ) * δ = r := mul_div_cancel₀ _ hm'.ne'
  let S (v : V) (i : ℕ) := ball d v (r + i * δ)
  have hs (v : V) (i : ℕ) : (S v i).Nonempty := by
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hd.self]
    positivity
  have hrad (v : V) (i : ℕ) (hi : i < m) (z : V) (hz : z ∈ S v i) : d v z ≤ 2 * r := by
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    have h := mul_le_mul_of_nonneg_right hi' hδ.le
    linarith only [(mem_filter.mp hz).2, h, hmδ]
  refine ⟨fun v i => S v i.val, fun v i => hs v i.val, fun _ _ => rfl,
    ?_, fun v i => hrad v i.val i.isLt, ?_⟩
  · intro v
    -- Each ball can be represented by its farthest member.
    let B (z : V) := ball d v (d v z)
    have hb : (univ.image B).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    refine (card_le_card ?_).trans hb
    intro T hT
    obtain ⟨i, _, rfl⟩ := mem_image.mp hT
    obtain ⟨z, hz, hmax⟩ := exists_max_image (S v i.val) (d v) (hs v i.val)
    refine mem_image.mpr ⟨z, mem_univ _, ?_⟩
    ext w
    exact ⟨fun hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.trans (mem_filter.mp hz).2⟩,
      fun hw => mem_filter.mpr ⟨mem_univ _, hmax w hw⟩⟩
  intro X x y hxy A U hu
  obtain ⟨k, hk, hlo, hhi⟩ := grid_shift hδ hmδ (hd.nonneg x y) hxy (hmin x y)
  have hsub (v w : V) (h : d w v ≤ k * δ) (i : ℕ) : S v i ⊆ S w (k + i) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Nat.cast_add, add_mul]
    linarith only [hd.tri w v z, h, (mem_filter.mp hz).2]
  have hst := hsub x y (by rwa [hd.symm y x])
  have hts := hsub y x hlo
  have hbound (v : V) (hv : d x v ≤ r) (i : ℕ) (hi : i < m)
      (z : V) (hz : z ∈ S v i) : |X z - A| ≤ U :=
    hu z (mem_filter.mpr ⟨mem_univ _, by
      linarith only [hd.tri x v z, hv, hrad v i hi z hz]⟩)
  have hf := hbound x (by simpa only [hd.self] using hr.le)
  have hg := hbound y hxy
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu x (mem_filter.mpr
    ⟨mem_univ _, by rw [hd.self]; positivity⟩))
  let f (v : V) (i : ℕ) := ((S v i).sup' (hs v i) X + (S v i).inf' (hs v i) X) / 2
  have hsum : |(∑ i ∈ range m, f x i) - (∑ i ∈ range m, f y i)| ≤ 2 * k * U :=
    abs_sub_le_iff.mpr ⟨midpoint_shift hk (S x) (S y) (hs x) (hs y) hst hts X A U hf hg,
      midpoint_shift hk (S y) (S x) (hs y) (hs x) hts hst X A U hg hf⟩
  change |av (fun i : Fin m => f x i.val) - av (fun i : Fin m => f y i.val)| ≤ _
  unfold av RAMLib.Random.mean
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, Fintype.card_fin,
    ← sub_div, abs_div, abs_of_pos hm']
  refine (div_le_div_of_nonneg_right hsum hm'.le).trans ?_
  rw [div_le_div_iff₀ hm' hr, ← hmδ]
  calc
    _ = ((k : ℝ) * δ) * (2 * U * m) := by ring
    _ ≤ (2 * d x y) * (2 * U * m) :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = _ := by ring

/-- A uniform average of midranges over radii in `[r, 2r)`.
The same grid controls every pair of centers at distance at most `r`,
and each center gives at most `Fintype.card V` distinct balls. -/
theorem radii [DecidableEq V] {d : V → V → ℝ} (hd : Valid d) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (_hm : 0 < m) (S : V → Fin m → Finset V) (hs : ∀ x i, (S x i).Nonempty),
      (∀ x, (univ.image (S x)).card ≤ Fintype.card V) ∧
      (∀ x i z, z ∈ S x i → d x z ≤ 2 * r) ∧
      ∀ (X : V → ℝ) (x y : V) (_h : d x y ≤ r) (A U : ℝ)
        (_u : ∀ z ∈ ball d x (3 * r), |X z - A| ≤ U),
        |av (fun i => ((S x i).sup' (hs x i) X + (S x i).inf' (hs x i) X) / 2) -
         av (fun i => ((S y i).sup' (hs y i) X + (S y i).inf' (hs y i) X) / 2)| ≤
          4 * d x y * U / r := by
  let m := univ.sup (fun p : V × V => ⌈r / d p.1 p.2⌉₊) + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨S, hs, _, h⟩ := radii_on_grid hd hr hm (grid_resolution d r)
  exact ⟨m, hm, S, hs, h⟩

end SC
