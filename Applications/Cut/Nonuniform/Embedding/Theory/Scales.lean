import Applications.Cut.Nonuniform.Embedding.Theory.Base

/-! One greedy scan chooses the scales for both the real embedding and
the executable rational sampler. -/
open Finset
namespace SC

section
variable {K : Type} [Field K] [LinearOrder K]

/-- Retain the first candidate at or above `lo` and advance the threshold
to eight times that candidate. -/
private def scanRadii : K → List K → Finset K
  | _, [] => ∅
  | lo, q :: qs =>
      if lo ≤ q then insert q (scanRadii (8 * q) qs) else scanRadii lo qs

private theorem scanRadii_spec [IsStrictOrderedRing K] (lo : K) (qs : List K) (hs : qs.Pairwise (· ≤ ·))
    (hp : ∀ q ∈ qs, 0 < q) :
    (∀ r ∈ scanRadii lo qs, r ∈ qs ∧ lo ≤ r) ∧
    (∀ q ∈ qs, lo ≤ q → ∃ r ∈ scanRadii lo qs, q < 8 * r ∧ r ≤ q) ∧
    (∀ r ∈ scanRadii lo qs, ∀ s ∈ scanRadii lo qs, r < s → 8 * r ≤ s) := by
  induction qs generalizing lo with
  | nil => simp [scanRadii]
  | cons q qs ih =>
    obtain ⟨hmin, hs'⟩ := List.pairwise_cons.mp hs
    have hq := hp q (List.mem_cons_self ..)
    have hp' : ∀ r ∈ qs, 0 < r := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    rw [scanRadii]
    split
    next h =>
      obtain ⟨hsub, hcov, hsep⟩ := ih (8 * q) hs' hp'
      refine ⟨?_, ?_, ?_⟩
      · intro r hr
        rcases mem_insert.mp hr with rfl | hr'
        · exact ⟨List.mem_cons_self .., h⟩
        · obtain ⟨hrm, hrl⟩ := hsub r hr'
          exact ⟨List.mem_cons_of_mem _ hrm, by linarith⟩
      · intro t ht _
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨t, mem_insert_self .., by linarith, le_rfl⟩
        · by_cases hlt : t < 8 * q
          · exact ⟨q, mem_insert_self .., hlt, hmin _ ht'⟩
          obtain ⟨r, hr, hrt⟩ := hcov _ ht' (le_of_not_gt hlt)
          exact ⟨r, mem_insert_of_mem hr, hrt⟩
      · intro r hr s hs hrs
        rcases mem_insert.mp hr with rfl | hr' <;> rcases mem_insert.mp hs with rfl | hs'
        · exact (lt_irrefl _ hrs).elim
        · exact (hsub _ hs').2
        · exact (hrs.not_ge (hmin _ (hsub _ hr').1)).elim
        · exact hsep _ hr' _ hs' hrs
    next h =>
      obtain ⟨hsub, hcov, hsep⟩ := ih lo hs' hp'
      refine ⟨fun r hr => ⟨List.mem_cons_of_mem _ (hsub r hr).1, (hsub r hr).2⟩, ?_, hsep⟩
      intro t ht hlt
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact (h hlt).elim
      · exact hcov _ ht' hlt

variable {V : Type} [Fintype V]

private def radiusCandidates (d : V → V → K) : Finset K :=
  (univ.image (fun p : V × V => d p.1 p.2 / 4096)).filter (0 < ·)

private def greedyScales (d : V → V → K) : Finset K :=
  scanRadii 0 ((radiusCandidates d).sort (· ≤ ·))

variable [IsStrictOrderedRing K]

private theorem greedyScales_spec (d : V → V → K) :
    let R := greedyScales d
    (∀ r ∈ R, 0 < r) ∧
    (∀ x y, 0 < d x y → ∃ r ∈ R, d x y / 32768 < r ∧ r ≤ d x y / 4096) ∧
    (∀ r ∈ R, ∀ s ∈ R, r < s → 8*r ≤ s) ∧
    R.card ≤ Fintype.card V * Fintype.card V ∧
    ∀ r ∈ R, ∃ x y, d x y / 4096 = r := by
  intro R
  let T := radiusCandidates d
  have hT : ∀ q ∈ T, 0 < q := fun _ hq => (mem_filter.mp hq).2
  obtain ⟨hsub, hcov, hsep⟩ := scanRadii_spec 0 _ (T.pairwise_sort (· ≤ ·))
    (fun q hq => hT q ((mem_sort _).mp hq))
  have sub : R ⊆ T := fun r hr => (mem_sort _).mp (hsub r hr).1
  refine ⟨fun r hr => hT r (sub hr), ?_, hsep, ?_, ?_⟩
  · intro x y hxy
    have hmem : d x y / 4096 ∈ T := mem_filter.mpr
      ⟨mem_image.mpr ⟨(x, y), mem_univ _, rfl⟩, by positivity⟩
    obtain ⟨r, hr, hlt, hle⟩ := hcov _ ((mem_sort _).mpr hmem) (hT _ hmem).le
    exact ⟨r, hr, by linarith, hle⟩
  · calc
      R.card ≤ T.card := card_le_card sub
      _ ≤ (univ.image (fun p : V × V => d p.1 p.2 / 4096)).card := card_filter_le ..
      _ ≤ (univ : Finset (V × V)).card := card_image_le
      _ = Fintype.card V * Fintype.card V := by rw [card_univ, Fintype.card_prod]

  · intro r hr
    obtain ⟨⟨x,y⟩,_,e⟩ := mem_image.mp (mem_filter.mp (sub hr)).1
    exact ⟨x,y,e⟩

end

/-- Sum lengths of ordered, nonoverlapping intervals contained in [0, b]. -/
private theorem sumGaps (R : Finset ℝ) (f g : ℝ → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hlo : ∀ r ∈ R, 0 ≤ f r)
    (hhi : ∀ r ∈ R, g r ≤ b)
    (hchain : ∀ r ∈ R, ∀ s ∈ R, r < s → g r ≤ f s) :
    ∑ r ∈ R, (g r - f r) ≤ b := by
  induction R using Finset.induction_on_max generalizing b with
  | empty => simpa using hb
  | insert a R hmax ih =>
    have ha := mem_insert_self a R
    have hR : R ⊆ insert a R := subset_insert ..
    have hsum := ih (f a) (hlo a ha) (fun r hr => hlo r (hR hr))
      (fun r hr => hchain r (hR hr) a ha (hmax r hr))
      (fun r hr s hs => hchain r (hR hr) s (hR hs))
    rw [sum_insert (fun ha' => (hmax a ha').false)]
    linarith [hhi a ha]

/-- Both summation bounds depend only on positivity and separation.
They apply to the abstract construction and to the rational algorithm. -/
theorem scale_estimates {V : Type} [Fintype V] [Nonempty V] {d : V → V → ℝ} (hd : Valid d)
    {R : Finset ℝ} (hpos : ∀ r ∈ R, 0 < r) (hsep : ∀ r ∈ R, ∀ s ∈ R, r < s → 8*r ≤ s) :
    (∀ h : ℝ, 0 ≤ h → ∑ r ∈ R.filter (fun r => r < h), r ≤ 2*h) ∧
    (∀ x, ∑ r ∈ R, Real.log (((ball d x (7*r)).card : ℝ) / ((ball d x r).card : ℝ)) ≤
      Real.log (Fintype.card V : ℝ)) := by
  constructor
  · intro h hh
    let S := R.filter (fun r => r < h)
    have hS : S ⊆ R := filter_subset ..
    calc
      ∑ r ∈ S, r = ∑ r ∈ S, (2*r - r) := sum_congr rfl (fun _ _ => by ring)
      _ ≤ 2*h := sumGaps S (fun r => r) (fun r => 2*r) (2*h) (by positivity)
        (fun r hr => (hpos r (hS hr)).le)
        (fun r hr => by linarith [(mem_filter.mp hr).2])
        (fun r hr s hs hrs => by linarith [hpos r (hS hr), hsep r (hS hr) s (hS hs) hrs])
  · intro x
    let B := fun t => ((ball d x t).card : ℝ)
    have hB : ∀ t, 0 < t → 1 ≤ B t := by
      intro t ht
      have hx : x ∈ ball d x t := mem_filter.mpr ⟨mem_univ _, by rw [hd.self]; exact ht.le⟩
      dsimp [B]
      exact_mod_cast (one_le_card.mpr ⟨x, hx⟩)
    have hBpos : ∀ t, 0 < t → 0 < B t := fun t ht => zero_lt_one.trans_le (hB t ht)
    calc
      ∑ r ∈ R, Real.log (B (7*r) / B r) =
          ∑ r ∈ R, (Real.log (B (7*r)) - Real.log (B r)) := by
        refine sum_congr rfl (fun r hr => ?_)
        have hr' := hpos r hr
        exact Real.log_div (hBpos _ (by positivity)).ne' (hBpos _ hr').ne'
      _ ≤ Real.log (Fintype.card V : ℝ) := by
        refine sumGaps R (fun r => Real.log (B r)) (fun r => Real.log (B (7*r))) _
          (Real.log_nonneg ?_) (fun r hr => Real.log_nonneg (hB r (hpos r hr))) ?_ ?_
        · exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
        · intro r hr
          have hr' := hpos r hr
          apply Real.log_le_log (hBpos (7*r) (by positivity))
          dsimp [B]
          exact_mod_cast (card_le_univ (ball d x (7*r)))
        · intro r hr s hs hrs
          have hr' := hpos r hr
          apply Real.log_le_log (hBpos (7*r) (by positivity))
          have hle : 7*r ≤ s := by linarith [hsep r hr s hs hrs]
          have hsubB : ball d x (7*r) ⊆ ball d x s := by
            intro y hy
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans hle⟩
          dsimp [B]
          exact_mod_cast card_le_card hsubB

/-- A finite set of scales covering every positive distance, with a
geometric tail bound and telescoping logarithmic ball growth. -/
theorem scales {V : Type} [Fintype V] [Nonempty V] {d : V → V → ℝ} (hd : Valid d) :
    ∃ R : Finset ℝ, (∀ r ∈ R, 0 < r) ∧
      (∀ x y, 0 < d x y → ∃ r ∈ R, d x y / 32768 < r ∧ r ≤ d x y / 4096) ∧
      (∀ h : ℝ, 0 ≤ h → ∑ r ∈ R.filter (fun r => r < h), r ≤ 2*h) ∧
      (∀ x, ∑ r ∈ R, Real.log (((ball d x (7*r)).card : ℝ) / ((ball d x r).card : ℝ)) ≤
        Real.log (Fintype.card V : ℝ)) ∧
      R.card ≤ Fintype.card V * Fintype.card V := by
  obtain ⟨hpos, hcov, hsep, hsize, _⟩ := greedyScales_spec d
  obtain ⟨htail, hlog⟩ := scale_estimates hd hpos hsep
  exact ⟨greedyScales d, hpos, hcov, htail, hlog, hsize⟩

variable {V : Type} [Fintype V]

/-- Select rational scales using only rational comparisons. -/
def rationalScales (d : V → V → ℚ) : Finset ℚ := greedyScales d

theorem rationalScales_card (d : V → V → ℚ) :
    (rationalScales d).card ≤ Fintype.card V * Fintype.card V :=
  (greedyScales_spec d).2.2.2.1

/-- Selection without a metric hypothesis. The chosen radii are input
candidates, and cover every positive candidate with a factor-eight gap. -/
theorem rationalScales_greedy (d : V → V → ℚ) :
    let R := rationalScales d
    (∀ r ∈ R, 0 < r) ∧ (∀ r ∈ R, ∃ x y, d x y / 4096 = r) ∧
    (∀ x y, 0 < d x y → ∃ r ∈ R, d x y / 32768 < r ∧ r ≤ d x y / 4096) ∧
    (∀ r ∈ R, ∀ s ∈ R, r < s → 8*r ≤ s) := by
  obtain ⟨pos,cov,sep,_,mem⟩ := greedyScales_spec d
  exact ⟨pos,mem,cov,sep⟩

/-- The executable rational family satisfies the same coverage, summation
and size estimates as the real scale construction. -/
theorem rationalScales_spec [Nonempty V] (d : V → V → ℚ)
    (hd : Valid (fun x y => (d x y : ℝ))) :
    let R := (rationalScales d).image (fun q : ℚ => (q : ℝ))
    (∀ r ∈ R, 0 < r) ∧
    (∀ x y, 0 < (d x y : ℝ) → ∃ r ∈ R, (d x y : ℝ) / 32768 < r ∧ r ≤ (d x y : ℝ) / 4096) ∧
    (∀ h : ℝ, 0 ≤ h → ∑ r ∈ R.filter (fun r => r < h), r ≤ 2*h) ∧
    (∀ x, ∑ r ∈ R, Real.log
      (((ball (fun a b => (d a b : ℝ)) x (7*r)).card : ℝ) /
       ((ball (fun a b => (d a b : ℝ)) x r).card : ℝ)) ≤ Real.log (Fintype.card V : ℝ)) ∧
    R.card ≤ Fintype.card V * Fintype.card V := by
  intro R
  obtain ⟨hpos', hcov, hsep, hsize, _⟩ := greedyScales_spec d
  have hpos : ∀ r ∈ R, 0 < r := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    exact Rat.cast_pos.mpr (hpos' _ hq)
  have hsep' : ∀ r ∈ R, ∀ s ∈ R, r < s → 8 * r ≤ s := by
    intro r hr s hs hrs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    exact_mod_cast hsep p hp q hq (Rat.cast_lt.mp hrs)
  obtain ⟨htail, hlog⟩ := scale_estimates hd hpos hsep'
  refine ⟨hpos, ?_, htail, hlog, card_image_le.trans hsize⟩
  intro x y hxy
  obtain ⟨q, hq, hlt, hle⟩ := hcov x y (Rat.cast_pos.mp hxy)
  exact ⟨q, mem_image.mpr ⟨q, hq, rfl⟩, by exact_mod_cast hlt, by exact_mod_cast hle⟩

end SC
