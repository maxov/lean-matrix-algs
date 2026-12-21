/-
  Exceptional currents, lecture pp. 19–21.

  The current for one target cut need not fit the edge capacities pointwise.
  We split it using the true edge loads, bound the imbalance of the exceptional
  part in two ways, then invoke the deterministic certificate.  All capacities
  in this file are normalized at the final scale.
-/
import AlgorithmMath.UniformCut.Cut.Certificate

namespace UniformCut.Current
open Std Lean.Grind CutCertificate

variable {R : Type} [CommRing R]
variable {V T I E : Type}

theorem eval_add (U : Cut V R) (f g : V → R) :
    U.eval (fun v => f v + g v) = U.eval f + U.eval g := by
  unfold Cut.eval
  rw [total_add, Semiring.left_distrib]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- The normalized flux through a single cut is bounded by the
    capacity-weighted average of edge congestion bounds. -/
structure CutLaw (es : List E) (U : Cut V R)
    (c w : E → R) (div : (E → R) → V → R) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  unit : total es w = 1
  bound : ∀ (j r : E → R), (∀ e, mag (j e) ≤ c e * r e) →
    mag (U.eval (div j)) ≤ total es (fun e => w e * r e)

/-- The properties of a graph used in the current-splitting argument. -/
structure Flux (vs : List V) (es : List E) (target : Cut V R) (test : I → Cut V R)
    (c : E → R) (share : Cut V R → E → R) (div : (E → R) → V → R) : Prop where
  add : ∀ f g : E → R, div (fun e => f e + g e) = fun v => div f v + div g v
  balanced : ∀ j, total vs (div j) = 0
  targetLaw : CutLaw es target c (share target) div
  testLaw : ∀ i, CutLaw es (test i) c (share (test i)) div

def low (K : R) (j r : E → R) (e : E) : R := if r e ≤ K then j e else 0

def high (K : R) (j r : E → R) (e : E) : R := if r e ≤ K then 0 else j e

def tailLoad (K x : R) : R := if x ≤ K then 0 else x

variable {vs : List V} {es : List E} {target : Cut V R} {test : I → Cut V R}
  {c : E → R} {share : Cut V R → E → R} {div : (E → R) → V → R}

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem split_eval (graph : Flux vs es target test c share div)
    (U : Cut V R) (K : R) (j r : E → R) :
    U.eval (div j) = U.eval (div (low K j r)) + U.eval (div (high K j r)) := by
  have split : (fun e => low K j r e + high K j r e) = j := by
    funext e
    unfold low high
    split <;> grind
  rw [← eval_add, ← graph.add, split]

theorem low_bound {U : Cut V R} {w : E → R} (law : CutLaw es U c w div)
    (K : R) {j r : E → R} (edge : ∀ e, mag (j e) ≤ c e * r e) :
    mag (U.eval (div (low K j r))) ≤ total es (fun e => w e * ordinary K (r e)) := by
  apply law.bound
  intro e
  unfold low ordinary
  split
  · exact edge e
  · unfold mag; split <;> grind

theorem high_score {U : Cut V R} {w : E → R} (law : CutLaw es U c w div)
    {K : R} (hK : 1 ≤ K) {j r : E → R} (pos : ∀ e, 0 ≤ r e)
    (edge : ∀ e, mag (j e) ≤ c e * r e) :
    K * mag (U.eval (div (high K j r))) ≤ total es (fun e => w e * (r e * r e)) := by
  have trunc : ∀ e, mag (high K j r e) ≤ c e * tailLoad K (r e) := by
    intro e
    unfold high tailLoad
    split
    · unfold mag; split <;> grind
    · exact edge e
  have f := OrderedRing.mul_le_mul_of_nonneg_left
    (law.bound _ _ trunc) (show 0 ≤ K by grind)
  have each : ∀ e, K * (w e * tailLoad K (r e)) ≤ w e * (r e * r e) := by
    intro e
    have small : K * tailLoad K (r e) ≤ r e * r e := by
      unfold tailLoad
      split
      · have nn := OrderedRing.mul_nonneg (pos e) (pos e)
        grind
      · exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) (pos e)
    have := OrderedRing.mul_le_mul_of_nonneg_left small (law.nonneg e)
    grind
  have bound := total_mono es each
  rw [total_scale] at bound
  grind

theorem high_net (graph : Flux vs es target test c share div)
    (i : I) {K : R} (hK : 1 ≤ K) {j r : E → R}
    (edge : ∀ e, mag (j e) ≤ c e * r e) (small : mag ((test i).eval (div j)) ≤ 1) :
    mag ((test i).eval (div (high K j r))) ≤ 1 + K := by
  have law := graph.testLaw i
  have each : ∀ e, share (test i) e * ordinary K (r e) ≤ K * share (test i) e := by
    intro e
    have le : ordinary K (r e) ≤ K := by unfold ordinary; split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left le (law.nonneg e)
    grind
  have bound := total_mono es each
  rw [total_scale, law.unit, Semiring.mul_one] at bound
  have lo := low_bound law K edge
  have net := split_eval graph (test i) K j r
  unfold mag at small lo ⊢
  split at small <;> split at lo <;> split <;> grind

/-- Combine the two exceptional-current estimates with the ordinary bound
    at the target and the capped-score argument from CutCertificate. -/
theorem result (vs : List V) (ts : List T) (es : List E)
    (target : Cut V R) (test : I → Cut V R) (K H A phi : R)
    (c : E → R) (share : Cut V R → E → R) (div : (E → R) → V → R)
    (j load : T → E → R)
    (rounds : 0 < total ts (fun _ => (1:R))) (hK : 1 ≤ K) (scale : 0 ≤ 16 * A * phi)
    (cover : Covers vs target test K) (graph : Flux vs es target test c share div)
    (pos : ∀ t e, 0 ≤ load t e) (edge : ∀ t e, mag (j t e) ≤ c e * load t e)
    (small : ∀ t i, mag ((test i).eval (div (j t))) ≤ 1)
    (fast : ∀ t, H ≤ 16 * A * phi * target.eval (div (j t)))
    (score : ∀ i, total ts (fun t => cap K (total es
      (fun e => share (test i) e * (load t e * load t e)))) ≤ 258 * total ts (fun _ => (1:R)))
    (cost : ∀ e, total ts (fun t => cap K (load t e * load t e)) ≤
      258 * total ts (fun _ => (1:R))) : H ≤ 8528 * A * phi := by
  refine certificate vs ts es target test K H A phi (share target) load
    (fun t => div (high K (j t) (load t)))
    (fun t i => total es (fun e => share (test i) e * (load t e * load t e)))
    rounds hK scale cover (fun t => graph.balanced _)
    (fun t i => high_score (graph.testLaw i) hK (pos t) (edge t))
    (fun t i => high_net graph i hK (edge t) (small t i))
    score graph.targetLaw.nonneg graph.targetLaw.unit pos cost ?_
  intro t
  have ordinaryBound := low_bound graph.targetLaw K (edge t)
  have out : target.eval (div (j t)) ≤
      total es (fun e => share target e * ordinary K (load t e)) +
      target.eval (div (high K (j t) (load t))) := by
    have net := split_eval graph target K (j t) (load t)
    unfold mag at ordinaryBound
    split at ordinaryBound <;> grind
  have upper := OrderedRing.mul_le_mul_of_nonneg_left out scale
  have := fast t
  grind

section OrientedGraph

variable [DecidableEq V]

/-- Indicator of membership in a vertex subset. -/
def indicator (xs : List V) (v : V) : R := if v ∈ xs then 1 else 0

/-- Cut incidence is +1, 0 or -1 depending on the orientation. -/
def incidence (src dst : E → V) (xs : List V) (e : E) : R :=
  indicator xs (src e) - indicator xs (dst e)

/-- For each vertex, sum outgoing currents and subtract incoming currents. -/
def divergence (es : List E) (src dst : E → V) (j : E → R) (v : V) : R :=
  total es (fun e => ((if src e = v then 1 else 0) -
    (if dst e = v then 1 else 0)) * j e)

def capacity (es : List E) (c : E → R) (src dst : E → V) (U : Cut V R) : R :=
  total es (fun e => mag (incidence src dst U.side e) * c e)

def shares (c : E → R) (src dst : E → V) (U : Cut V R) (e : E) : R :=
  U.invCap * (mag (incidence src dst U.side e) * c e)

/-- A cut represented without duplicate vertices and normalized by the
    reciprocal of its boundary capacity. -/
structure Normal (es : List E) (c : E → R) (src dst : E → V) (U : Cut V R) : Prop where
  nodup : U.side.Nodup
  pos : 0 ≤ U.invCap
  unit : U.invCap * capacity es c src dst U = 1

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_point (xs : List V) (x : V) (h : xs.Nodup) :
    total xs (fun v => if x = v then 1 else (0:R)) = indicator xs x := by
  induction xs with
  | nil => simp [total, indicator]
  | cons y ys ih =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp h
    rw [total, ih hn]
    unfold indicator
    simp only [List.mem_cons]
    split <;> split <;> split <;> grind

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem incidence_total (xs : List V) (src dst : E → V) (e : E) (k : R)
    (h : xs.Nodup) :
    total xs (fun v => ((if src e = v then 1 else 0) -
        (if dst e = v then 1 else 0)) * k) = incidence src dst xs e * k := by
  induction xs with
  | nil => simp [total, indicator, incidence]; grind
  | cons y ys ih =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp h
    rw [total, ih hn]
    unfold incidence indicator
    simp only [List.mem_cons]
    grind

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem divergence_sum (xs : List V) (es : List E) (src dst : E → V) (j : E → R)
    (h : xs.Nodup) :
    total xs (divergence es src dst j) =
      total es (fun e => incidence src dst xs e * j e) := by
  unfold divergence
  rw [total_swap xs es (fun v e =>
     ((if src e = v then 1 else 0) - (if dst e = v then 1 else 0)) * j e)]
  apply congrArg (total es)
  funext e
  exact incidence_total xs src dst e (j e) h

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem divergence_add (es : List E) (src dst : E → V) (f g : E → R) :
    divergence es src dst (fun e => f e + g e) =
      fun v => divergence es src dst f v + divergence es src dst g v := by
  funext v
  unfold divergence
  simp only [Semiring.left_distrib, total_add]

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem divergence_zero (vs : List V) (es : List E) (src dst : E → V)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (j : E → R) :
    total vs (divergence es src dst j) = 0 := by
  rw [divergence_sum vs es src dst j unique]
  apply total_zero
  intro e
  unfold incidence indicator
  rw [ite_eq_left (allV _), ite_eq_left (allV _)]
  grind

omit [DecidableEq V] in
theorem mag_mul (x y : R) : mag (x * y) = mag x * mag y := by
  unfold mag
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx]
    by_cases hy : y ≤ 0
    · have nn := OrderedRing.mul_nonneg_of_nonpos_of_nonpos hx hy
      rw [ite_eq_left hy]; split <;> grind
    · have nz := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ y by grind)
      rw [ite_eq_right hy, ite_eq_left nz]; grind
  · rw [ite_eq_right hx]
    by_cases hy : y ≤ 0
    · have zn := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by grind) hy
      rw [ite_eq_left hy, ite_eq_left zn]; grind
    · have zz := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y by grind)
      rw [ite_eq_right hy]; split <;> grind

omit [DecidableEq V] in
theorem mag_nonneg (x : R) : 0 ≤ mag x := by unfold mag; split <;> grind

theorem concrete_law (es : List E) (U : Cut V R) (c : E → R) (src dst : E → V)
    (pos : ∀ e, 0 ≤ c e) (st : Normal es c src dst U) :
    CutLaw es U c (shares c src dst U) (divergence es src dst) where
  nonneg e := OrderedRing.mul_nonneg st.pos (OrderedRing.mul_nonneg (mag_nonneg _) (pos e))
  unit := by unfold shares; rw [total_scale]; exact st.unit
  bound j r h := by
    unfold Cut.eval
    rw [divergence_sum U.side es src dst j st.nodup, mag_mul]
    have im : mag U.invCap = U.invCap := by
      have := st.pos
      unfold mag
      split <;> grind
    rw [im]
    have small := mag_total es (fun e => incidence src dst U.side e * j e)
    have estim := OrderedRing.mul_le_mul_of_nonneg_left small st.pos
    rw [← total_scale] at estim
    refine Std.IsPreorder.le_trans _ _ _ estim (total_mono es ?_)
    intro e
    rw [mag_mul]
    unfold shares
    have bound := OrderedRing.mul_le_mul_of_nonneg_left (h e)
        (OrderedRing.mul_nonneg st.pos (mag_nonneg (incidence src dst U.side e)))
    grind

/-- The abstract graph hypotheses in result follow from the usual
    oriented incidence matrix. Parallel edges, if any, are handled separately. -/
theorem concrete (vs : List V) (es : List E) (target : Cut V R)
    (test : I → Cut V R) (c : E → R) (src dst : E → V)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (pos : ∀ e, 0 ≤ c e)
    (st : Normal es c src dst target) (si : ∀ i, Normal es c src dst (test i)) :
    Flux vs es target test c (shares c src dst) (divergence es src dst) where
  add := divergence_add es src dst
  balanced := divergence_zero vs es src dst allV unique
  targetLaw := concrete_law es target c src dst pos st
  testLaw i := concrete_law es (test i) c src dst pos (si i)

/- Summing over a side equals inserting its indicator in the full sum.
    Both the side and the universe must be enumerated without repetition. -/
omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_indicator (vs xs : List V) (f : V → R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (side : xs.Nodup) :
    total vs (fun v => indicator xs v * f v) = total xs f := by
  let a := fun v x : V => f v * (if v = x then 1 else 0)
  have rows : (fun v => indicator xs v * f v) = fun v => total xs (a v) := by
    funext v
    unfold a
    rw [total_scale, total_point xs v side, CommRing.mul_comm]
  rw [rows, total_swap vs xs a]
  apply congrArg (total xs)
  funext x
  have coeff : (fun v => a v x) = fun v => f x * (if x = v then 1 else 0) := by
    funext v
    unfold a
    split <;> split <;> grind
  rw [coeff, total_scale, total_point vs x unique]
  unfold indicator
  rw [ite_eq_left (allV x), Semiring.mul_one]

omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_complement (vs xs : List V) (f : V → R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (side : xs.Nodup) :
    total vs (fun v => (1 - indicator xs v) * f v) = total vs f - total xs f := by
  have eq : (fun v => (1 - indicator xs v) * f v) =
      fun v => f v + (-1) * (indicator xs v * f v) := by
    funext v
    grind
  rw [eq, total_add, total_scale, total_indicator vs xs f allV unique side]
  grind

/-- A zero-sum demand bounded by one at every vertex has imbalance across a
    cut bounded by the smaller side. The capacity hypothesis is only needed
    on the tested cuts, not on a general target. -/
theorem test_bound (vs : List V) (es : List E) (U : Cut V R) (c : E → R)
    (src dst : E → V) (d : V → R) (allV : ∀ v, v ∈ vs) (unique : vs.Nodup)
    (st : Normal es c src dst U) (bal : total vs d = 0) (pt : ∀ v, mag (d v) ≤ 1)
    (large : total U.side (fun _ => (1:R)) ≤ capacity es c src dst U ∨
      total vs (fun _ => (1:R)) - total U.side (fun _ => (1:R)) ≤ capacity es c src dst U) :
    mag (U.eval d) ≤ 1 := by
  have cap : mag (total U.side d) ≤ capacity es c src dst U := by
    rcases large with direct | other
    · have tri := mag_total U.side d
      have sum := total_mono U.side pt
      grind
    · have each : ∀ v, mag ((1 - indicator U.side v) * d v) ≤
          (1 - indicator U.side v) * (1:R) := by
        intro v
        have h := pt v
        unfold indicator
        split
        · unfold mag; split <;> grind
        · have eq : (1 - (0:R)) * d v = d v := by grind
          rw [eq]
          grind
      have bound := total_mono vs each
      have tri := mag_total vs (fun v => (1 - indicator U.side v) * d v)
      rw [total_complement vs U.side d allV unique st.nodup, bal] at tri
      rw [total_complement vs U.side (fun _ => (1:R)) allV unique st.nodup] at bound
      have symm : ∀ x : R, mag (0 - x) = mag x := by
        intro x
        unfold mag
        split <;> split <;> grind
      rw [symm] at tri
      exact Std.IsPreorder.le_trans _ _ _ tri
        (Std.IsPreorder.le_trans _ _ _ bound other)
  have h := OrderedRing.mul_le_mul_of_nonneg_left cap st.pos
  have eq : mag U.invCap = U.invCap := by
    have := st.pos
    unfold mag
    split <;> grind
  unfold Cut.eval
  rw [mag_mul, eq]
  rw [st.unit] at h
  exact h
end OrientedGraph

end UniformCut.Current
