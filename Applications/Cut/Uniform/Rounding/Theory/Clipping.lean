/-
  Returning from polynomially bounded capacities to the original graph.
  A maximum spanning tree can supply the threshold and fallback certificate.
  Its construction, and the algorithm for merging parallel edges, are external.
-/
import Applications.Cut.Uniform.Cut.Theory.Start

namespace UniformCut.Clipping
open Std Lean.Grind CutCertificate Sides

variable {V E R : Type} [DecidableEq V] [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
variable {vs : List V} {es : List E} {src dst : E → V} {u : E → R} {t : R}

/-- The lightest maximum-spanning-tree edge has weight t. Every cut costs
    at least t, and its fundamental cut F has original expansion at most m t. -/
structure Certificate (vs : List V) (es : List E) (src dst : E → V)
    (u : E → R) (t : R) (F : Side R vs) : Prop where
  positive : 0 < t
  threshold : ∀ S : Side R vs, t ≤ cost es u src dst S.val
  fallback : value vs es u src dst F ≤ count R es * t
  density : count R es ≤ (count R vs)^2

def floor (vs : List V) (t : R) : R := t * ((count R vs)^5)⁻¹
def ceiling (vs : List V) (es : List E) (t : R) : R := 2 * count R es * count R vs * t

def clip (vs : List V) (es : List E) (t : R) (u : E → R) (e : E) : R :=
  if ceiling vs es t ≤ u e then ceiling vs es t
  else if u e ≤ floor vs t then floor vs t else u e

/-- Compare both candidates in the original capacities. -/
def choose (vs : List V) (es : List E) (src dst : E → V)
    (u : E → R) (Y F : Side R vs) : Side R vs :=
  if value vs es u src dst Y ≤ value vs es u src dst F then Y else F

variable {F : Side R vs}

omit [DecidableEq V] [DecidableLE R] in
theorem count_one (xs : List V) (ne : xs ≠ []) : (1:R) ≤ count R xs := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil xs ne
  exact CutCertificate.term_le_total xs (fun _ => (1:R)) (fun _ => OrderedRing.zero_le_one) i hi

omit [DecidableEq V] in
theorem vertices (S : Side R vs) : (1:R) ≤ count R vs := by
  have hr := bal_le_right R vs S.val
  have hl := bal_le_left R vs S.val
  have hp := S.property.2
  apply count_one
  intro h
  have z : count R vs = 0 := by rw [h]; rfl
  rw [z] at hr
  grind

theorem edges (cert : Certificate vs es src dst u t F) : (1:R) ≤ count R es := by
  apply count_one
  intro h
  have z := cert.threshold F
  rw [h] at z
  change t ≤ 0 at z
  exact Preorder.not_ge_of_lt cert.positive z

omit [DecidableEq V] [DecidableLE R] in
theorem one_pow {n : R} (h : 1 ≤ n) (k : Nat) : 1 ≤ n^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact le_refl _
  | succ k ih =>
    have g := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ n by grind)
    rw [Semiring.pow_succ]
    grind

theorem endpoints (cert : Certificate vs es src dst u t F) :
    0 < floor vs t ∧ floor vs t ≤ ceiling vs es t := by
  have hn := vertices F
  have hm := edges cert
  have ht := cert.positive
  have pow := one_pow hn 5
  have hp : (0:R) < (count R vs)^5 := by grind
  have hprod := OrderedRing.mul_le_mul_of_nonneg_right hm (show (0:R) ≤ count R vs by grind)
  have ht' := OrderedRing.mul_le_mul_of_nonneg_right hprod (Preorder.le_of_lt ht)
  have ht'' := OrderedRing.mul_le_mul_of_nonneg_right hn (Preorder.le_of_lt ht)
  have hi := Field.IsOrdered.inv_pos_iff.mpr hp
  have he := OrderedRing.mul_le_mul_of_nonneg_right pow (Preorder.le_of_lt hi)
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt hp), Semiring.one_mul] at he
  have hf := OrderedRing.mul_le_mul_of_nonneg_left he (Preorder.le_of_lt ht)
  unfold floor ceiling
  exact ⟨OrderedRing.mul_pos ht hi, by grind⟩

theorem range (cert : Certificate vs es src dst u t F) (e : E) :
    floor vs t ≤ clip vs es t u e ∧ clip vs es t u e ≤ ceiling vs es t := by
  have h := (endpoints cert).2
  unfold clip
  split
  · grind
  · split <;> grind

theorem positive (cert : Certificate vs es src dst u t F) (e : E) :
    0 < clip vs es t u e :=
  Preorder.lt_of_lt_of_le (endpoints cert).1 (range cert e).1

/-- The total possible upward perturbation, measured in units of t. -/
theorem floor_budget (cert : Certificate vs es src dst u t F) :
    floor vs t * count R es ≤ t * ((count R vs)^3)⁻¹ := by
  have hn := vertices F
  have h₃ : (0:R) < (count R vs)^3 := by have := one_pow hn 3; grind
  have h₅ : (0:R) < (count R vs)^5 := by have := one_pow hn 5; grind
  have g := OrderedRing.mul_le_mul_of_nonneg_left cert.density
    (Preorder.le_of_lt (endpoints cert).1)
  refine Std.IsPreorder.le_trans _ _ _ g ?_
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h₃).mp
  rw [Semiring.mul_assoc, ← Semiring.pow_add, Semiring.mul_assoc t,
    Field.inv_mul_cancel (Preorder.ne_of_gt h₃), Semiring.mul_one]
  change floor vs t * (count R vs)^5 ≤ t
  unfold floor
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt h₅), Semiring.mul_one]
  exact le_refl _

/-- Every competitor remains competitive after clipping, including a cut
    that crosses a decreased edge. Decreases can only help this inequality. -/
theorem compare (cert : Certificate vs es src dst u t F) (hu : ∀ e, 0 < u e)
    (S : Side R vs) :
    value vs es (clip vs es t u) src dst S ≤
      (1 + ((count R vs)^3)⁻¹) * value vs es u src dst S := by
  have hp := (endpoints cert).1
  have each : ∀ e,
      mag (Current.incidence src dst S.val e) * clip vs es t u e ≤
      mag (Current.incidence src dst S.val e) * u e + floor vs t := by
    intro e
    have he := hu e
    have bit : mag (Current.incidence src dst S.val e) = (0:R) ∨
        mag (Current.incidence src dst S.val e) = (1:R) := by
      unfold Current.incidence Current.indicator mag
      split <;> split <;> split <;> grind
    unfold clip
    rcases bit with h | h <;> rw [h] <;> split <;> grind
  have sum := total_mono es each
  rw [total_add, total_const] at sum
  change cost es (clip vs es t u) src dst S.val ≤
    cost es u src dst S.val + floor vs t * count R es at sum
  have power := one_pow (vertices F) 3
  have hp3 := Field.IsOrdered.inv_pos_iff.mpr (show (0:R) < (count R vs)^3 by grind)
  have up := OrderedRing.mul_le_mul_of_nonneg_right (cert.threshold S) (Preorder.le_of_lt hp3)
  have budget := floor_budget cert
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right S.property.2).mp
  rw [value_mul, Semiring.mul_assoc, value_mul]
  grind

/-- If no decreased edge crosses Y, its original cost is no larger.
    If one does, that edge alone pays for the original fallback cut. -/
theorem candidate (g : Graph vs es src dst) (cert : Certificate vs es src dst u t F)
    (Y : Side R vs) :
    value vs es u src dst (choose vs es src dst u Y F) ≤
      value vs es (clip vs es t u) src dst Y := by
  by_cases reduced : ∃ e, mag (Current.incidence src dst Y.val e) = (1:R) ∧
      ceiling vs es t ≤ u e
  · obtain ⟨e, cross, top⟩ := reduced
    let paid := fun a => mag (Current.incidence src dst Y.val a) * clip vs es t u a
    have nn : ∀ a, 0 ≤ paid a := fun a => OrderedRing.mul_nonneg
      (Current.mag_nonneg _) (Preorder.le_of_lt (positive cert a))
    have upper := CutCertificate.term_le_total es paid nn e (g.allE e)
    have eq : paid e = ceiling vs es t := by
      unfold paid
      rw [cross, Semiring.one_mul]
      unfold clip
      exact ite_eq_left top
    rw [eq] at upper
    change ceiling vs es t ≤ cost es (clip vs es t u) src dst Y.val at upper
    have other := bal_le_right R vs Y.val
    have side := bal_le_left R vs Y.val
    have ht := cert.positive
    have hm := edges cert
    have hn := vertices Y
    have p := OrderedRing.mul_nonneg (show (0:R) ≤ count R es by grind) (Preorder.le_of_lt ht)
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left
      (show bal R vs Y.val ≤ 2 * count R vs by grind) p
    have useF : value vs es u src dst F ≤ value vs es (clip vs es t u) src dst Y := by
      refine Std.IsPreorder.le_trans _ _ _ cert.fallback ?_
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right Y.property.2).mp
      rw [value_mul]
      unfold ceiling at upper
      grind
    unfold choose
    split <;> grind
  · have each : ∀ e, mag (Current.incidence src dst Y.val e) * u e ≤
          mag (Current.incidence src dst Y.val e) * clip vs es t u e := by
      intro e
      have bit : mag (Current.incidence src dst Y.val e) = (0:R) ∨
          mag (Current.incidence src dst Y.val e) = (1:R) := by
        unfold Current.incidence Current.indicator mag
        split <;> split <;> split <;> grind
      rcases bit with h | h
      · rw [h]; grind
      · have below : ¬ceiling vs es t ≤ u e := fun hyp => reduced ⟨e,h,hyp⟩
        rw [h, Semiring.one_mul, Semiring.one_mul]
        unfold clip
        rw [ite_eq_right below]
        split <;> grind
    have cheaper : value vs es u src dst Y ≤ value vs es (clip vs es t u) src dst Y := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right Y.property.2).mp
      rw [value_mul, value_mul]
      exact total_mono es each
    unfold choose
    split <;> grind

/-- Any pointwise approximation on the clipped graph transfers to the
    original input, with at most a factor 1 + n⁻³. -/
theorem transfer (g : Graph vs es src dst) (cert : Certificate vs es src dst u t F)
    (hu : ∀ e, 0 < u e) (Y : Side R vs) (factor : R) (hf : 0 ≤ factor)
    (good : ∀ S : Side R vs, value vs es (clip vs es t u) src dst Y ≤
      factor * value vs es (clip vs es t u) src dst S) (S : Side R vs) :
    value vs es u src dst (choose vs es src dst u Y F) ≤
      (1 + ((count R vs)^3)⁻¹) * factor * value vs es u src dst S := by
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (compare cert hu S) hf
  have step := Std.IsPreorder.le_trans _ _ _ (candidate g cert Y) (good S)
  rw [CommRing.mul_comm (1 + _), Semiring.mul_assoc]
  exact Std.IsPreorder.le_trans _ _ _ step bound

/-- A looser version with a constant multiplier. -/
theorem transfer_two (g : Graph vs es src dst) (cert : Certificate vs es src dst u t F)
    (hu : ∀ e, 0 < u e) (Y : Side R vs) (factor : R) (hf : 0 ≤ factor)
    (good : ∀ S : Side R vs, value vs es (clip vs es t u) src dst Y ≤
      factor * value vs es (clip vs es t u) src dst S) (S : Side R vs) :
    value vs es u src dst (choose vs es src dst u Y F) ≤
      2 * factor * value vs es u src dst S := by
  have power := one_pow (vertices S) 3
  have hp : (0:R) < (count R vs)^3 := by grind
  have weak := OrderedRing.mul_le_mul_of_nonneg_right power
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hp))
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt hp), Semiring.one_mul] at weak
  have vpos : 0 ≤ value vs es u src dst S := OrderedRing.mul_nonneg
    (Preorder.le_of_lt (Preorder.lt_of_lt_of_le cert.positive (cert.threshold S)))
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr S.property.2))
  have loss : 1 + ((count R vs)^3)⁻¹ ≤ 2 := by grind
  exact Std.IsPreorder.le_trans _ _ _ (transfer g cert hu Y factor hf good S)
    (OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right loss hf) vpos)

/-- A nontrivial side has at least one vertex on both sides. -/
theorem balance_one (g : Graph vs es src dst) (S : Side R vs) : 1 ≤ bal R vs S.val := by
  have bp := bal_pos S
  have left := bal_le_left R vs S.val
  have right := bal_le_right R vs S.val
  have l : (1:R) ≤ count R S.val := by
    apply count_one
    intro zero
    have z : count R S.val = 0 := by rw [zero]; rfl
    rw [z] at left
    grind
  have r : (1:R) ≤ count R vs - count R S.val := by
    rw [← Start.complement_count g S]
    apply count_one
    intro zero
    rw [← Start.complement_count g S, zero] at right
    change bal R vs S.val ≤ 0 at right
    grind
  unfold bal
  split <;> assumption

/-- Only two edge facts about the threshold are needed. A spanning tree
    with every tree edge at least t supplies the witness on each cut. Its
    lightest-edge cut supplies the second fact by the maximality exchange. -/
theorem from_edges (g : Graph vs es src dst) (hu : ∀ e, 0 < u e)
    (ht : 0 < t) (density : count R es ≤ (count R vs)^2)
    (witness : ∀ S : Side R vs, ∃ e, ¬ (src e ∈ S.val ↔ dst e ∈ S.val) ∧ t ≤ u e)
    (top : ∀ e, ¬ (src e ∈ F.val ↔ dst e ∈ F.val) → u e ≤ t) :
    Certificate vs es src dst u t F := by
  refine ⟨ht, ?_, ?_, density⟩
  · intro S
    obtain ⟨e, cross, high⟩ := witness S
    have one : mag (Current.incidence src dst S.val e) = (1:R) := by
      unfold Current.incidence Current.indicator mag
      split <;> split <;> split <;> grind
    have le := CutCertificate.term_le_total es
      (fun a => mag (Current.incidence src dst S.val a) * u a)
      (fun a => OrderedRing.mul_nonneg (Current.mag_nonneg _) (Preorder.le_of_lt (hu a))) e (g.allE e)
    rw [one, Semiring.one_mul] at le
    exact Std.IsPreorder.le_trans _ _ _ high le
  · have point (e : E) : mag (Current.incidence src dst F.val e) * u e ≤ t := by
      by_cases eq : src e ∈ F.val ↔ dst e ∈ F.val
      · have zero : mag (Current.incidence src dst F.val e) = (0:R) := by
          unfold Current.incidence Current.indicator mag
          split <;> split <;> split <;> grind
        rw [zero]; grind
      · have one : mag (Current.incidence src dst F.val e) = (1:R) := by
          unfold Current.incidence Current.indicator mag
          split <;> split <;> split <;> grind
        rw [one, Semiring.one_mul]; exact top e eq
    have bound := total_mono es point
    rw [total_const es t] at bound
    have bp := balance_one g F
    obtain ⟨e,h⟩ := witness F
    have m := count_one (R:=R) es (List.ne_nil_of_mem (g.allE e))
    have nn := OrderedRing.mul_nonneg (show (0:R) ≤ count R es by grind) (Preorder.le_of_lt ht)
    have comp := OrderedRing.mul_le_mul_of_nonneg_left bp nn
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right F.property.2).mp
    rw [value_mul]
    change cost es u src dst F.val ≤ t * count R es at bound
    grind

/-- There is a crossing edge attaining the maximum on each side. -/
theorem peak (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (u : E → R) (S : Side R vs) :
    ∃ e, ¬ (src e ∈ S.val ↔ dst e ∈ S.val) ∧
      ∀ a, ¬ (src a ∈ S.val ↔ dst a ∈ S.val) → u a ≤ u e := by
  let xs := es.filter (fun e => decide (¬ (src e ∈ S.val ↔ dst e ∈ S.val)))
  have mem (e : E) : e ∈ xs ↔ ¬ (src e ∈ S.val ↔ dst e ∈ S.val) := by
    simp [xs, g.allE]
  obtain ⟨a, _, ha⟩ := crossing g conn S
  obtain ⟨e, he, best⟩ := Start.minimum xs (fun e => -u e)
    (List.ne_nil_of_mem ((mem a).mpr ha))
  refine ⟨e, (mem e).mp he, ?_⟩
  intro b hb
  have le := best b ((mem b).mpr hb)
  grind

/-- Threshold existence without any algorithmic claim. Minimize the largest
    crossing edge over cuts by minimizing over the finite list of edge values
    that occur as such maxima. This can replace a tree for a pure existence
    proof. The efficient method still uses a maximum spanning tree. -/
theorem exists_certificate (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (density : count R es ≤ (count R vs)^2)
    (S₀ : Side R vs) : ∃ (t : R) (F : Side R vs), Certificate vs es src dst u t F := by
  classical
  let feasible := fun e => ∃ S : Side R vs,
    ∀ a, ¬ (src a ∈ S.val ↔ dst a ∈ S.val) → u a ≤ u e
  let xs := es.filter (fun e => decide (feasible e))
  have mem (e : E) : e ∈ xs ↔ feasible e := by simp [xs, g.allE]
  obtain ⟨a, _, ha⟩ := peak g conn u S₀
  have ne := List.ne_nil_of_mem ((mem a).mpr ⟨S₀, ha⟩)
  obtain ⟨e, he, least⟩ := Start.minimum xs u ne
  obtain ⟨F, top⟩ := (mem e).mp he
  refine ⟨u e, F, from_edges g hu (hu e) density ?_ top⟩
  intro S
  obtain ⟨b, cross, upper⟩ := peak g conn u S
  exact ⟨b, cross, least b ((mem b).mpr ⟨S, upper⟩)⟩

/-- The dynamic range after clipping is at most 2 m n⁶. No edge weight
    above or below the two thresholds enters the bound. -/
theorem ratio (cert : Certificate vs es src dst u t F) (e f : E) :
    clip vs es t u e ≤ 2 * count R es * (count R vs)^6 * clip vs es t u f := by
  have n := vertices F
  have m := edges cert
  have n6 := one_pow n 6
  have n5 : (0:R) < (count R vs)^5 := by have := one_pow n 5; grind
  have pos := OrderedRing.mul_nonneg (show (0:R) ≤ 2 * count R es by grind)
    (show (0:R) ≤ (count R vs)^6 by grind)
  have mult := OrderedRing.mul_le_mul_of_nonneg_left (range cert f).1 pos
  have norm : 2 * count R es * (count R vs)^6 * floor vs t = ceiling vs es t := by
    have inv := Field.mul_inv_cancel (Preorder.ne_of_gt n5)
    have pow : (count R vs)^6 = (count R vs)^5 * count R vs :=
      Semiring.pow_succ (count R vs) 5
    unfold ceiling floor
    rw [pow]
    grind
  rw [norm] at mult
  exact Std.IsPreorder.le_trans _ _ _ (range cert e).2 mult

end UniformCut.Clipping
