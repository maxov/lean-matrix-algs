import Applications.Cut.Nonuniform.Rounding.Theory.Sampler

/-!
Exact evaluation after preprocessing. A scale is represented by a rational
weight, the inner balls, and one list of distinct outer balls per vertex.
The list entries carry rational frequencies. The evaluator uses only these
tables, rational coordinates, and two families of signs.
-/

open Finset
namespace SC
variable {V I : Type}

/-- All data needed for one scale, with no radius or distance oracle. -/
structure RationalScale (V : Type) where
  weight : ℚ
  inner : V → Finset V
  rows : V → List (Finset V × ℚ)

/-- The empty branch makes the evaluator total on arbitrary input tables.
Rows coming from the grid contain only nonempty balls. -/
def rationalMidpoint (s : Finset V) (X : V → ℚ) : ℚ :=
  if h : s.Nonempty then (s.sup' h X + s.inf' h X) / 2 else 0

def rationalMean (s : Finset V) (f : V → ℚ) : ℚ :=
  (∑ x ∈ s, f x) / s.card

def rationalSign (b : Bool) : ℚ := if b then 1 else -1

def rationalProj [Fintype I] (v : I → ℚ) (ε : I → Bool) : ℚ :=
  ∑ i, rationalSign (ε i) * v i

def weightedMidpoints (row : List (Finset V × ℚ)) (X : V → ℚ) : ℚ :=
  (row.map fun p => p.2 * rationalMidpoint p.1 X).sum

def RationalScale.eval (T : RationalScale V) (f : V → ℚ) (x : V) : ℚ :=
  weightedMidpoints (T.rows x) (fun z => rationalMean (T.inner z) f)

/-- The same coordinate signs are used for every scale. -/
def rationalSampler [Fintype I] {n : ℕ} (v : V → I → ℚ) (T : Fin n → RationalScale V)
    (ε : I → Bool) (σ : Fin n → Bool) (x : V) : ℚ :=
  let f := fun z => rationalProj (v z) ε
  ∑ j, rationalSign (σ j) * ((T j).weight * (T j).eval f x)

theorem rationalSign_cast (b : Bool) : (rationalSign b : ℝ) = sg b := by
  cases b <;> simp [rationalSign, sg]

theorem rationalProj_cast [Fintype I] (v : I → ℚ) (ε : I → Bool) :
    (rationalProj v ε : ℝ) = proj (fun i => (v i : ℝ)) ε := by
  simp only [rationalProj, proj, Rat.cast_sum, Rat.cast_mul, rationalSign_cast]

theorem rationalMean_cast (s : Finset V) (f : V → ℚ) :
    (rationalMean s f : ℝ) = mean s (fun x => (f x : ℝ)) := by
  simp only [rationalMean, mean, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]

theorem rationalMidpoint_cast {s : Finset V} (hs : s.Nonempty) (X : V → ℚ) :
    (rationalMidpoint s X : ℝ) = midpoint s hs (fun z => (X z : ℝ)) := by
  rw [rationalMidpoint, dite_eq_left hs, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  unfold midpoint
  exact congrArg (fun a : ℝ => a / 2) (congrArg₂ (· + ·)
    (map_finset_sup' (Rat.castOrderEmbedding (K := ℝ)) hs X)
    (map_finset_inf' (Rat.castOrderEmbedding (K := ℝ)) hs X))

variable [Fintype V] [DecidableEq V]

/-- Reference compression for a given grid. Scanning the uncompressed grid is
part of this conversion, never part of evaluating a sign sample. -/
def Grid.row (g : Grid V) (x : V) : List (Finset V × ℚ) :=
  ((List.finRange g.m).map (g.sets x)).dedup.map fun B =>
    (B, ((univ.filter fun i => g.sets x i = B).card : ℚ) / g.m)

private theorem row_support (g : Grid V) (x : V) :
    ((List.finRange g.m).map (g.sets x)).dedup.toFinset = univ.image (g.sets x) := by
  ext B
  simp [List.mem_finRange]

theorem Grid.row_length (g : Grid V) (x : V) :
    (g.row x).length ≤ Fintype.card V := by
  rw [Grid.row, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_dedup _),
    row_support]
  exact g.small x

theorem Grid.row_cast (g : Grid V) (x : V) (X : V → ℚ) :
    (weightedMidpoints (g.row x) X : ℝ) =
      av (fun i => midpoint (g.sets x i) (g.ne x i) (fun z => (X z : ℝ))) := by
  rw [weightedMidpoints, Grid.row, List.map_map,
    ← List.sum_toFinset _ (List.nodup_dedup _), row_support, Rat.cast_sum]
  refine Eq.trans ?_ (Eq.trans
    (grid_compress (g.sets x) (fun B => (rationalMidpoint B X : ℝ))).symm ?_)
  · simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  · exact congrArg av (funext fun i => rationalMidpoint_cast (g.ne x i) X)

/-- Specification of the preprocessing step. Number the scales and replace
the real distance tests by finite sets before drawing the signs. -/
noncomputable def Plan.table (P : Plan V) (d : V → V → ℝ)
    (j : Fin P.radii.card) : RationalScale V :=
  let r : ℝ := P.radii.equivFin.symm j
  ⟨P.weight r, fun z => ball d z (4 * r), (P.grids r).row⟩

/-- Bounds on the number of scales and the length of each compressed row do not
depend on the size of the uncompressed grid. -/
theorem Plan.table_size (P : Plan V) (d : V → V → ℝ) :
    P.radii.card ≤ Fintype.card V * Fintype.card V ∧
    ∀ j x, ((P.table d j).rows x).length ≤ Fintype.card V :=
  ⟨P.size, fun j x => Grid.row_length (P.grids (P.radii.equivFin.symm j)) x⟩

variable [Fintype I]

/-- Exact agreement at every vertex, for every choice of the two sign
families. Only the correspondence with a real plan uses the scale labels. -/
theorem rationalSampler_cast (d : V → V → ℝ) (v : V → I → ℚ) (P : Plan V)
    (w : Coins I P.radii) (x : V) :
    (rationalSampler v (P.table d) w.1 (w.2 ∘ P.radii.equivFin.symm) x : ℝ) =
      sampler d (fun z i => (v z i : ℝ)) P w x := by
  unfold rationalSampler sampler proj
  rw [Rat.cast_sum]
  refine Fintype.sum_equiv P.radii.equivFin.symm _ _ (fun j => ?_)
  simp only [Rat.cast_mul, rationalSign_cast, Function.comp_apply, Plan.table,
    RationalScale.eval, Grid.row_cast, rationalMean_cast, rationalProj_cast, score, smooth]

/-- Relabeling the independent scale signs preserves the full distribution
of the output vector, including the probability of any sweep event. -/
theorem rationalSampler_av [DecidableEq I] (d : V → V → ℝ) (v : V → I → ℚ)
    (P : Plan V) (F : (V → ℝ) → ℝ) :
    av (fun w : (I → Bool) × (Fin P.radii.card → Bool) =>
      F (fun x => (rationalSampler v (P.table d) w.1 w.2 x : ℝ))) =
    av (fun w => F (sampler d (fun z i => (v z i : ℝ)) P w)) := by
  let e : Coins I P.radii ≃ ((I → Bool) × (Fin P.radii.card → Bool)) :=
    (Equiv.refl _).prodCongr (P.radii.equivFin.arrowCongr (Equiv.refl Bool))
  exact (av_equiv e _ _ (fun w =>
    congrArg F (funext fun x => (rationalSampler_cast d v P w x).symm))).symm

end SC
