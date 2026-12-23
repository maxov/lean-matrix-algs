/-
  Deterministic error analysis for Cauchy probes (lecture pp. 22–23).

  There are TWO separate majority events for each edge. More than half the
  ideal samples must lie above the lower threshold, and more than half below
  the upper threshold. The two sets of probes need not coincide. No probability
  statement or independence of numerical errors is used in this file.
-/
import Applications.Cut.Uniform.Spectral.Theory.Basic
import Applications.Cut.Uniform.Network.Theory.Basic
import Applications.Cut.Uniform.Game.Theory.Basic

namespace UniformCut.Sketch
open Std Lean.Grind CutCertificate Spectral

variable {R V E J : Type} [Field R]

theorem difference [DecidableEq V] (vs : List V) (es : List E)
    (src dst : E → V) (w : E → R) (x y : V → R) (i : V) :
    system vs es src dst w (fun v => x v - y v) i =
      system vs es src dst w x i - system vs es src dst w y i := by
  unfold system
  have per (j : V) : Ground.adj es src dst w i j * ((x i - y i) - (x j - y j)) =
      Ground.adj es src dst w i j * (x i - x j) - Ground.adj es src dst w i j * (y i - y j) :=
    by grind
  simp only [per, CutEntropy.total_sub]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Unit diagonal plus a nonnegative Laplacian dominates the identity.
    Thus the absolute solution error is no larger than the residual. -/
theorem solve_error [DecidableEq V] (vs : List V) (es : List E)
    (src dst : E → V) (w : E → R) (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (g f y r : V → R) (τ : R)
    (ideal : ∀ i, system vs es src dst w f i = g i)
    (raw : ∀ i, system vs es src dst w y i = g i + r i)
    (tol : dot vs r r ≤ τ*τ) :
    let d := fun i => y i - f i
    dot vs d d ≤ τ*τ := by
  let d := fun i => y i - f i
  have eq : system vs es src dst w d = r := by
    funext i
    unfold d
    rw [difference, raw, ideal]
    grind
  have energy : 0 ≤ form es src dst w d d := by
    apply CutCertificate.total_nonneg
    intro e
    apply OrderedRing.mul_nonneg (hw e)
    have := OrderedRing.sq_nonneg (a := d (src e) - d (dst e))
    grind
  have low := weak vs es src dst w nd allV d d
  rw [eq] at low
  have high := complete_square vs r d 1 1
  change dot vs d d ≤ τ*τ
  grind

theorem coordinate (vs : List V) (d : V → R) (τ : R) (hτ : 0 ≤ τ)
    (allV : ∀ v, v ∈ vs) (bound : dot vs d d ≤ τ*τ) (i : V) :
    -τ ≤ d i ∧ d i ≤ τ := by
  have nn (v : V) : 0 ≤ d v * d v := by
    have := OrderedRing.sq_nonneg (a := d v)
    grind
  have step : d i * d i ≤ dot vs d d := CutCertificate.term_le_total vs _ nn i (allV i)
  constructor
  · by_cases good : -τ ≤ d i
    · exact good
    · have bad : 0 < -τ-d i := by grind
      have bad' : 0 < τ-d i := by grind
      have := OrderedRing.mul_pos bad bad'
      grind
  · by_cases good : d i ≤ τ
    · exact good
    · have bad : 0 < d i - τ := by grind
      have bad' : 0 < d i + τ := by grind
      have := OrderedRing.mul_pos bad bad'
      grind

def signed (w c a b : R) : R := (2*c)⁻¹ * (w*(a-b))

theorem signed_eq (w c a b : R) (hc : 0 < c) : 2*c*signed w c a b = w*(a-b) := by
  unfold signed
  rw [← Semiring.mul_assoc, Field.mul_inv_cancel (show 2*c ≠ 0 by grind), Semiring.one_mul]

variable [DecidableLE R]

/-- Uniform shifts of the computed solution cancel before measuring the drop.
    This includes recentering with the empirical mean. -/
theorem edge_error {w c τ a b x y : R} (m : R)
    (hc : 0 < c) (hw : 0 ≤ w) (precision : w * τ ≤ c)
    (left : -τ ≤ x - a ∧ x - a ≤ τ) (right : -τ ≤ y - b ∧ y - b ≤ τ) :
    mag (mag (signed w c (x-m) (y-m)) - mag (signed w c a b)) ≤ 1 := by
  let X := signed w c (x-m) (y-m)
  let Y := signed w c a b
  have h : 2*c*X = w*((x-m)-(y-m)) := signed_eq _ _ _ _ hc
  have k : 2*c*Y = w*(a-b) := signed_eq _ _ _ _ hc
  have pos : 0 < 2*c := by grind
  have bd : X-Y ≤ 1 := by
    have p := OrderedRing.mul_le_mul_of_nonneg_left
      (show (x-m)-(y-m)-(a-b) ≤ 2*τ by grind) hw
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
    grind
  have bd' : Y-X ≤ 1 := by
    have p := OrderedRing.mul_le_mul_of_nonneg_left
      (show a-b-((x-m)-(y-m)) ≤ 2*τ by grind) hw
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
    grind
  change mag (mag X - mag Y) ≤ 1
  unfold mag
  split <;> split <;> split <;> grind

def sample (src dst : E → V) (w c : E → R) (f : V → R) (e : E) : R :=
  mag (signed (w e) (c e) (f (src e)) (f (dst e)))

/-- The two one-sided strict majority events for absolute ideal samples. -/
structure Tails (js : List J) (L : R) (ideal : J → R) : Prop where
  low : total js (fun _ => (1:R)) <
    2 * total js (fun j => if L ≤ 2*ideal j then (1:R) else 0)
  high : total js (fun _ => (1:R)) <
    2 * total js (fun j => if ideal j ≤ 2*L then (1:R) else 0)

/-- A joint majority in [L/2, 2L] is sufficient, but is stronger than
    needed and should not be assumed likely for Cauchy probes. -/
theorem tails_of_interval (js : List J) (L : R) (x : J → R)
    (joint : total js (fun _ => (1:R)) <
      2 * total js (fun j => if L ≤ 2*x j ∧ x j ≤ 2*L then (1:R) else 0)) :
    Tails js L x := by
  have lo (j : J) :
      (if L ≤ 2*x j ∧ x j ≤ 2*L then (1:R) else 0) ≤
        (if L ≤ 2*x j then (1:R) else 0) := by split <;> split <;> grind
  have hi (j : J) :
      (if L ≤ 2*x j ∧ x j ≤ 2*L then (1:R) else 0) ≤
        (if x j ≤ 2*L then (1:R) else 0) := by split <;> split <;> grind
  have l := total_mono js lo
  have h := total_mono js hi
  exact ⟨by grind, by grind⟩

private theorem lower_indicator {L x y m : R} (err : mag (y-x) ≤ 1)
    (bad : 2*m + 2 < L) :
    (if L ≤ 2*x then (1:R) else 0) ≤ Sweep.point (Sweep.part true (y-m)) 0 := by
  unfold mag at err
  by_cases hi : L ≤ 2*x
  · have pos : 0 < y-m := by split at err <;> grind
    have sq := OrderedRing.mul_pos pos pos
    simp only [hi, ↓reduceIte, Sweep.point, Sweep.part, ite_eq_right (show ¬ y-m ≤ 0 by grind)]
    split <;> grind
  · rw [ite_eq_right hi]
    unfold Sweep.point
    split <;> grind

private theorem upper_indicator {L x y m : R} (err : mag (y-x) ≤ 1)
    (bad : 2*L + 1 < m) :
    (if x ≤ 2*L then (1:R) else 0) ≤ Sweep.point (Sweep.part false (y-m)) 0 := by
  unfold mag at err
  by_cases hi : x ≤ 2*L
  · have neg : y-m < 0 := by split at err <;> grind
    have sq := OrderedRing.mul_pos_of_neg_of_neg neg neg
    simp only [hi, Bool.false_eq_true, ↓reduceIte, Sweep.point, Sweep.part,
      ite_eq_left (show y-m ≤ 0 by grind)]
    split <;> grind
  · rw [ite_eq_right hi]
    unfold Sweep.point
    split <;> grind

/-- Any median of the computed samples meets the price game's two bounds. -/
theorem median_bound (js : List J) (L m : R) (ideal approx : J → R)
    (ok : Tails js L ideal) (err : ∀ j, mag (approx j - ideal j) ≤ 1)
    (med : Sweep.Median js (fun j => approx j - m)) :
    L ≤ 2*m + 2 ∧ m ≤ 2*L + 1 := by
  constructor
  · apply Classical.byContradiction
    intro bad
    have low := ok.low
    have sd := med true
    unfold Sweep.side at sd
    have bd := total_mono js (fun j => lower_indicator (err j) (show 2*m+2 < L by grind))
    grind
  · apply Classical.byContradiction
    intro bad
    have hi := ok.high
    have sd := med false
    unfold Sweep.side at sd
    have bd := total_mono js (fun j => upper_indicator (err j) (show 2*L+1 < m by grind))
    grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Deterministic identity behind the use of stable probes. -/
theorem linear_form (vs : List V) (src dst : E → V) (w c : E → R)
    (P : V → V → R) (g : V → R) (e : E) :
    sample src dst w c (Voltages.applyP vs P g) e =
      mag (total vs (fun v => signed (w e) (c e) (P (src e) v) (P (dst e) v) * g v)) := by
  unfold sample signed Voltages.applyP
  rw [← CutEntropy.total_sub, ← total_scale, ← total_scale]
  apply congrArg mag
  apply congrArg (total vs)
  funext v
  grind

/-- The L¹ norm of the coefficients is the true normalized edge load.
    The probabilistic step relating this to the Cauchy scale is separate. -/
theorem scale (vs : List V) (src dst : E → V) (w c tv load : E → R)
    (P : V → V → R) (e : E)
    (hc : 0 < c e) (hw : 0 ≤ w e) (flow : c e * load e = w e * tv e)
    (tvEq : 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v))) :
    total vs (fun v => mag (signed (w e) (c e) (P (src e) v) (P (dst e) v))) = load e := by
  have hm : mag (w e) = w e := by unfold mag; split <;> grind
  have hh : 0 < 2*c e := by grind
  have hmi : mag ((2*c e)⁻¹) = (2*c e)⁻¹ := by
    have := Field.IsOrdered.inv_pos_iff.mpr hh
    unfold mag
    split <;> grind
  have per (v : V) :
      mag (signed (w e) (c e) (P (src e) v) (P (dst e) v)) =
      (2*c e)⁻¹ * (w e * mag (P (dst e) v - P (src e) v)) := by
    unfold signed
    rw [Current.mag_mul, Current.mag_mul, hmi, hm, Energy.reverse_mag]
  simp only [per, total_scale]
  rw [← tvEq]
  have cancel := Field.inv_mul_cancel (Preorder.ne_of_gt hh)
  have eq : w e * (2 * tv e) = 2*c e * load e := by grind
  rw [eq, ← Semiring.mul_assoc, cancel, Semiring.one_mul]

variable [DecidableEq V]

/-- All input residuals are certified before subtracting any constant shift.
    The same probes can be shared across all edges. -/
theorem samples (vs : List V) (es : List E) (src dst : E → V)
    (w c : E → R) (P : V → V → R) (g y r : J → V → R) (shift : J → R) (τ : R)
    (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 < c e)
    (mix : Voltages.Resolvent es src dst w P)
    (raw : ∀ j i, system vs es src dst w (y j) i = g j i + r j i)
    (tol : ∀ j, dot vs (r j) (r j) ≤ τ*τ)
    (nonneg : 0 ≤ τ) (precision : ∀ e, w e * τ ≤ c e) :
    ∀ e j, mag (sample src dst w c (fun v => y j v - shift j) e -
      sample src dst w c (Voltages.applyP vs P (g j)) e) ≤ 1 := by
  have sol := Network.solves vs es src dst w P nd allV mix
  intro e j
  let f := Voltages.applyP vs P (g j)
  have solved : ∀ i, system vs es src dst w f i = g j i := fun i => (sol _ i).symm
  have bound := solve_error vs es src dst w nd allV hw (g j) f (y j) (r j) τ
    solved (raw j) (tol j)
  have box := coordinate vs (fun i => y j i - f i) τ nonneg allV bound
  exact edge_error (shift j) (hc e) (hw e) (precision e) (box (src e)) (box (dst e))

/-- Construct one median per edge and discharge the numeric bounds of
    Game.Run.low and Game.Run.high. The independent-probe tail estimates
    remain explicit assumptions about the ideal mathematical samples. -/
theorem estimates (vs : List V) (es : List E) (src dst : E → V)
    (w c load : E → R) (P : V → V → R)
    (js : List J) (g y r : J → V → R) (shift : J → R) (τ : R)
    (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 < c e)
    (mix : Voltages.Resolvent es src dst w P)
    (raw : ∀ j i, system vs es src dst w (y j) i = g j i + r j i)
    (tol : ∀ j, dot vs (r j) (r j) ≤ τ*τ)
    (nonneg : 0 ≤ τ) (precision : ∀ e, w e * τ ≤ c e)
    (tails : ∀ e, Tails js (load e)
      (fun j => sample src dst w c (Voltages.applyP vs P (g j)) e)) :
    ∃ estimate : E → R,
      (∀ e, Sweep.Median js
        (fun j => sample src dst w c (fun v => y j v - shift j) e - estimate e)) ∧
      (∀ e, load e ≤ 2 * estimate e + 2) ∧
      (∀ e, estimate e ≤ 2 * load e + 1) := by
  have err := samples vs es src dst w c P g y r shift τ nd allV hw hc mix raw tol nonneg precision
  let approx := fun e j => sample src dst w c (fun v => y j v - shift j) e
  have med := fun e => Sweep.median js (approx e)
  let out := fun e => Classical.choose (med e)
  have valid (e : E) : Sweep.Median js (fun j => approx e j - out e) :=
    Classical.choose_spec (med e)
  have pair (e : E) := median_bound js (load e) (out e) _ (approx e) (tails e) (err e) (valid e)
  exact ⟨out, valid, fun e => (pair e).1, fun e => (pair e).2⟩

end UniformCut.Sketch
