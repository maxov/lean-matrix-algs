/-
  Multiplicative weights for uniform sparsest cut (lecture pp. 18–19, 22).
  Tests and rounds are lists. The trace records fast rounds in chronological
  order, omitting sweep rounds since those leave all weights unchanged.
-/
import Algorithms.Cut.Common.Theory.Certificate

namespace UniformCut.Weights
open Std Lean.Grind CutCertificate
variable {T I R : Type} [Field R]

/-- The actual uncapped update for a single round. -/
def step (K : R) (w e : I → R) (i : I) : R :=
  w i * (1 + e i * (K*K)⁻¹)

/-- In each round, p is the normalized current weight vector.
    The initial state for the main theorem is the constant vector one. -/
def Trace (tests : List I) (K : R) (est p : T → I → R) : List T → (I → R) → Prop
  | [], _ => True
  | t :: ts, w =>
    (∀ i, w i = total tests w * p t i) ∧ Trace tests K est p ts (step K w (est t))

variable [LE R] [LT R]

/-- The only log identities used in the analysis, restricted to positive inputs. -/
structure LogLaws (log : R → R) : Prop where
  mul : ∀ {x y}, 0 < x → 0 < y → log (x * y) = log x + log y
  upper : ∀ {x}, 0 < x → log x ≤ x - 1

variable [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {log : R → R}

theorem LogLaws.one (laws : LogLaws log) : log 1 = 0 := by
  have h := laws.mul OrderedRing.zero_lt_one OrderedRing.zero_lt_one
  rw [Semiring.mul_one] at h
  grind

/-- Supporting line inequality, with denominators cleared. -/
theorem LogLaws.support (laws : LogLaws log) {x y : R} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have hr := OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hy)
  have hlog := laws.mul hr hy
  have h := OrderedRing.mul_le_mul_of_nonneg_right (laws.upper hr) (Preorder.le_of_lt hy)
  have he : x * y⁻¹ * y = x := by
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hy), Semiring.mul_one]
  rw [he] at hlog
  rw [hlog]
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib, he] at h
  grind

theorem LogLaws.mono (laws : LogLaws log) {x y : R} (hx : 0 < x) (hxy : x ≤ y) :
    log x ≤ log y := by
  have hy : 0 < y := by grind
  have h := laws.support hx hy
  by_cases good : log x ≤ log y
  · exact good
  · have hg := OrderedRing.mul_pos hy (show 0 < log x - log y by grind)
    grind

theorem step_pos {r q : R} (hr : 0 < r) (hq : 0 ≤ q) :
    0 < 1 + q * r⁻¹ := by
  have := OrderedRing.mul_nonneg hq (Field.IsOrdered.inv_nonneg_iff.mpr (Preorder.le_of_lt hr))
  grind

omit [IsLinearOrder R] [OrderedRing R] in
theorem step_log (laws : LogLaws log) {r q : R} (hr : 0 < r)
    (hq : 0 < 1 + q * r⁻¹) :
    log (r + q) = log (1 + q * r⁻¹) + log r := by
  have h := laws.mul hq hr
  rw [Semiring.right_distrib, Semiring.one_mul, Semiring.mul_assoc,
    Field.inv_mul_cancel (Preorder.ne_of_gt hr), Semiring.mul_one] at h
  exact h

theorem lower_growth (laws : LogLaws log) {r q : R} (hr : 0 < r) (hq : 0 ≤ q) :
    q ≤ (r + q) * log (1 + q * r⁻¹) := by
  have h := laws.support hr (show 0 < r+q by grind)
  rw [step_log laws hr (step_pos hr hq)] at h
  grind

theorem upper_growth (laws : LogLaws log) {r q : R} (hr : 0 < r) (hq : 0 ≤ q) :
    r * log (1 + q * r⁻¹) ≤ q := by
  have h := laws.support (show 0 < r+q by grind) hr
  rw [step_log laws hr (step_pos hr hq)] at h
  grind

theorem term_le (tests : List I) {w : I → R} (h : ∀ i, 0 < w i)
    {i : I} (hi : i ∈ tests) : w i ≤ total tests w :=
  term_le_total tests w (fun j => Preorder.le_of_lt (h j)) i hi

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_step (tests : List I) {w e p : I → R} (K : R)
    (norm : ∀ i, w i = total tests w * p i) :
    total tests (step K w e) =
    total tests w * (1 + total tests (fun i => p i * e i) * (K*K)⁻¹) := by
  have h : step K w e =
      (fun i => w i + (total tests w * (K*K)⁻¹) * (p i * e i)) := by
    funext i
    unfold step
    rw [norm i]
    grind
  rw [h, total_add, total_scale]
  grind

/-- The increase of log total weight, times K², is at most the estimated
    score bound. The normalization is needed only for the sum of weights. -/
theorem total_growth (laws : LogLaws log) (tests : List I) {K : R}
    (hr : 0 < K*K) {w e p : I → R} (norm : ∀ i, w i = total tests w * p i)
    (hW : 0 < total tests w) (hW' : 0 < total tests (step K w e))
    (bound : total tests (fun i => p i * e i) ≤ 128) :
    (K*K) * (log (total tests (step K w e)) - log (total tests w)) ≤ 128 := by
  have ha := OrderedRing.mul_le_mul_of_nonneg_right bound
    (Field.IsOrdered.inv_nonneg_iff.mpr (Preorder.le_of_lt hr))
  have hb := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedAdd.add_le_left ha 1) (Preorder.le_of_lt hW)
  have hc : total tests (step K w e) ≤ total tests w * (1 + 128 * (K*K)⁻¹) := by
    rw [total_step tests K norm]
    grind
  have ht := laws.mono hW' hc
  have hp : (0:R) ≤ 128 := by grind
  rw [laws.mul hW (step_pos hr hp)] at ht
  have hd := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt hr)
  have hx := upper_growth laws hr hp
  grind

variable [DecidableLE R]

/-- A true score below its estimate contributes at least its capped value
    divided by 2K² to the increase of the log of its weight. -/
theorem capped_growth (laws : LogLaws log) {K e q : R} (hr : 0 < K*K)
    (he : 0 ≤ e) (hqe : q ≤ e) :
    cap K q ≤ 2 * (K*K) * log (1 + e * (K*K)⁻¹) := by
  have h1 : cap K q ≤ e := by unfold cap; split <;> grind
  have h2 : cap K q ≤ K*K := by unfold cap; split <;> grind
  have a := OrderedRing.mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt hr)
  have b := OrderedRing.mul_le_mul_of_nonneg_right h2 he
  have c := OrderedRing.mul_le_mul_of_nonneg_left (lower_growth laws hr he)
    (show 0 ≤ 2 * (K*K) by grind)
  by_cases h : cap K q ≤ 2 * (K*K) * log (1 + e * (K*K)⁻¹)
  · exact h
  · have bad := OrderedRing.mul_lt_mul_of_pos_right
      (show 2 * (K*K) * log (1 + e * (K*K)⁻¹) < cap K q by grind)
      (show 0 < K*K + e by grind)
    grind

/-- Generalized inductive invariant. The starting weight distribution can
    be arbitrary. The potential is 2K² times the negative log share of i. -/
theorem regret_from (ts : List T) (tests : List I) (K : R) (Q est p : T → I → R)
    (laws : LogLaws log) (hr : 0 < K*K)
    (hQ : ∀ t i, 0 ≤ Q t i) (dominates : ∀ t i, Q t i ≤ est t i)
    (avg : ∀ t, total tests (fun i => p t i * est t i) ≤ 128)
    (i : I) (hi : i ∈ tests) (w : I → R) (pos : ∀ j, 0 < w j)
    (updates : Trace tests K est p ts w) :
    total ts (fun t => cap K (Q t i)) ≤
      2 * (K*K) * (log (total tests w) - log (w i)) + 256 * total ts (fun _ => (1:R)) := by
  induction ts generalizing w with
  | nil =>
    have le := laws.mono (pos i) (term_le tests pos hi)
    have head := OrderedRing.mul_le_mul_of_nonneg_left le (Preorder.le_of_lt hr)
    simp only [total]
    grind
  | cons t ts ih =>
    rw [Trace] at updates
    obtain ⟨norm, later⟩ := updates
    have estPos (j : I) : 0 ≤ est t j := by
      have eq := dominates t j
      have pp := hQ t j
      grind
    have nextPos (j : I) : 0 < step K w (est t) j :=
      OrderedRing.mul_pos (pos j) (step_pos hr (estPos j))
    have wPos := Preorder.lt_of_lt_of_le (pos i) (term_le tests pos hi)
    have wNextPos := Preorder.lt_of_lt_of_le (nextPos i) (term_le tests nextPos hi)
    have upper := total_growth laws tests hr norm wPos wNextPos (avg t)
    have lower := capped_growth laws hr (estPos i) (dominates t i)
    have rest := ih _ nextPos later
    have e : log (step K w (est t) i) = log (w i) + log (1 + est t i * (K*K)⁻¹) :=
      laws.mul (pos i) (step_pos hr (estPos i))
    rw [e] at rest
    simp only [total]
    grind

/-- Lecture (9), with the conservative estimated scores from page 22.
    For N tests, only T ≥ K² log N is needed here. The stated iteration
    count ceil(K² log(2N)) also ensures at least one round. -/
theorem regret (ts : List T) (tests : List I) (K : R) (Q est p : T → I → R)
    (log : R → R) (laws : LogLaws log) (hK : 1 ≤ K) (allTests : ∀ i, i ∈ tests)
    (hQ : ∀ t i, 0 ≤ Q t i) (dominates : ∀ t i, Q t i ≤ est t i)
    (updates : Trace tests K est p ts (fun _ => 1))
    (avg : ∀ t, total tests (fun i => p t i * est t i) ≤ 128)
    (time : (K*K) * log (total tests (fun _ => (1:R))) ≤ total ts (fun _ => (1:R))) :
    ∀ i, total ts (fun t => cap K (Q t i)) ≤ 258 * total ts (fun _ => (1:R)) := by
  intro i
  have hk : 0 < K := by grind
  have main := regret_from ts tests K Q est p laws (OrderedRing.mul_pos hk hk)
    hQ dominates avg i (allTests i) (fun _ => 1) (fun _ => OrderedRing.zero_lt_one) updates
  rw [laws.one] at main
  grind

end UniformCut.Weights
