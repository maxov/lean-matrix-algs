import Applications.Cut.Nonuniform.Reduction.Theory.Algorithm
import Applications.Cut.Nonuniform.Rounding.Theory.Amplify

/-! Amplification for the executable algorithm. -/
open Finset
namespace SC
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Selection uses only rational comparisons, and never divides by a demand. -/
def better (C D : V → V → ℚ) (S T : Finset V) :=
  if 0 < rationalCutCost D S ∧
    (rationalCutCost D T ≤ 0 ∨ rationalCutCost C S * rationalCutCost D T ≤
      rationalCutCost C T * rationalCutCost D S) then S else T

def best (C D : V → V → ℚ) : List (Finset V) → Finset V
  | [] => ∅
  | S :: tail => better C D S (best C D tail)

def repeatCut (v : V → I → ℚ) (C D : V → V → ℚ) {m : ℕ} (w : Fin m → Seed v) :=
  best C D ((List.finRange m).map (fun i => roundCut v C D (w i)))

variable {C D : V → V → ℚ} {d : V → V → ℝ}

private theorem wins_of_ratio {S T : Finset V} (hp : 0 < cost (realWeights D) d)
    (hs : 0 < rationalCutCost D S)
    (hk : rationalCutCost C S * rationalCutCost D T ≤ rationalCutCost C T * rationalCutCost D S)
    (ht : wins (realWeights C) (realWeights D) d T) :
    wins (realWeights C) (realWeights D) d S := by
  rw [← Rat.cast_pos (K := ℝ), rationalCutCost_cast] at hs
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_mul] at hk
  simp only [rationalCutCost_cast] at hk
  have hr := (div_le_div_iff₀ hs ht.1).mpr hk
  exact ⟨hs, (div_le_div_iff₀ hs hp).mp (hr.trans ((div_le_div_iff₀ ht.1 hp).mpr ht.2))⟩

private theorem best_wins (hp : 0 < cost (realWeights D) d) (L : List (Finset V))
    (h : ∃ S ∈ L, wins (realWeights C) (realWeights D) d S) :
    wins (realWeights C) (realWeights D) d (best C D L) := by
  induction L with
  | nil => simp at h
  | cons S L ih =>
    let T := best C D L
    obtain ⟨s, hmem, hw⟩ := h
    simp only [List.mem_cons] at hmem
    rw [best, better]
    rcases hmem with rfl | hm
    · have hp' : 0 < rationalCutCost D s := by
        rw [← Rat.cast_pos (K := ℝ), rationalCutCost_cast]
        exact hw.1
      split
      · exact hw
      · rename_i hbad
        have hbad' := mt (And.intro hp') hbad
        rw [not_or] at hbad'
        exact wins_of_ratio hp (lt_of_not_ge hbad'.1) (not_le.mp hbad'.2).le hw
    · have ht := ih ⟨s,hm,hw⟩
      have hpt : 0 < rationalCutCost D T := by
        rw [← Rat.cast_pos (K := ℝ), rationalCutCost_cast]
        exact ht.1
      split
      · rename_i hgood
        exact wins_of_ratio hp hgood.1 (hgood.2.resolve_left hpt.not_ge) ht
      · exact ht

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
theorem valid_vectors (v : V → I → ℚ)
    (ht : ∀ x y z, distances v x z ≤ distances v x y + distances v y z) :
    Valid (realWeights (distances v)) :=
  Valid.of_energy (coord v) (coord_eq v) fun x y z => by
    simpa only [realWeights, Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr (ht x y z)

omit [DecidableEq V] in
theorem seed_size (v : V → I → ℚ) :
    Fintype.card (Seed v) ≤ 2^(Fintype.card I + Fintype.card V * Fintype.card V) := by
  simp only [Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (rationalScales_card _) _)

/-- The actual returned cut has the guarantee. This includes selection of the
best trial and does not require an oracle to identify a successful sample. -/
theorem repeat_success (v : V → I → ℚ)
    (ht : ∀ x y z, distances v x z ≤ distances v x y + distances v y z)
    (hn : 2 ≤ Fintype.card V) (C D : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hp : 0 < cost (realWeights D) (realWeights (distances v))) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤
    prob (fun w : Fin m → Seed v => wins (realWeights C) (realWeights D)
      (realWeights (distances v)) (repeatCut v C D w)) := by
  let E (w : Seed v) := wins (realWeights C) (realWeights D)
      (realWeights (distances v)) (roundCut v C D w)
  have h : 1/67108864 ≤ prob E := algorithm_success v (valid_vectors v ht) hn C D hc hw hp
  have h1 : prob E ≤ 1 := by
    classical
    unfold prob
    exact av_bound fun w => by split <;> norm_num
  calc
    _ ≤ 1 - (1 - prob E)^m :=
      sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left h _) _) _
    _ = prob (fun w : Fin m → Seed v => ∃ i, E (w i)) := (prob_repeat E m).symm
    _ ≤ _ := by
      apply prob_mono
      rintro w ⟨i, hi⟩
      exact best_wins hp _ ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hi⟩
end SC
