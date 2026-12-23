/-
  Escape from the centered quadratic gap, lecture pp. 4 and 20–21.
  The proof uses only the action of the walk on functions. A spectral
  hypothesis is expressed as a quadratic inequality on mean-zero vectors.
-/
import Applications.Cut.Uniform.Network.Theory.Current

namespace UniformCut.Escape
open Std Lean.Grind CutCertificate Current

variable {R : Type} [CommRing R]
variable {V E : Type} [DecidableEq V]

/-- Subtracting the mean gives a valid test vector for the gap. -/
theorem centered (vs xs : List V) (m : R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (side : xs.Nodup)
    (mean : m * total vs (fun _ => (1:R)) = total xs (fun _ => (1:R))) :
    total vs (fun v => indicator xs v - m) = 0 := by
  have f : (fun v => indicator xs v - m) =
      fun v => indicator xs v * (1:R) + (-m) := by funext v; grind
  rw [f, total_add, total_indicator vs xs _ allV unique side, total_const vs (-m)]
  grind

/-- The quadratic form against a centered indicator counts signed outflow
    on its positive side for every balanced demand. -/
theorem center_outflow (vs xs : List V) (m : R) (d : V → R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (side : xs.Nodup)
    (bal : total vs d = 0) :
    total vs (fun v => (indicator xs v - m) * d v) = total xs d := by
  have f : (fun v => (indicator xs v - m) * d v) =
      fun v => indicator xs v * d v + (-m) * d v := by funext v; grind
  rw [f, total_add, total_indicator vs xs d allV unique side, total_scale, bal]
  grind

theorem norm_identity (vs xs : List V) (m : R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (side : xs.Nodup) :
    total vs (fun v => (indicator xs v - m) * (indicator xs v - m)) =
      (1-m)^2 * total xs (fun _ => (1:R)) +
        m^2 * (total vs (fun _ => (1:R)) - total xs (fun _ => (1:R))) := by
  have f : (fun v => (indicator xs v - m) * (indicator xs v - m)) =
      fun v => (1-m)^2 * (indicator xs v * 1) + m^2 * ((1-indicator xs v) * 1) := by
    funext v
    unfold indicator
    split <;> grind
  rw [f, total_add, total_scale, total_scale vs (m^2),
       total_indicator vs xs _ allV unique side, total_complement vs xs _ allV unique side]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The smaller side of the cut gives a lower bound for every shift,
    since 2 ((1−m)² + m²) ≥ 1. -/
theorem norm_lower (vs xs : List V) (m b : R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (nodup : xs.Nodup)
    (bpos : 0 < b) (side : b ≤ total xs (fun _ => (1:R)))
    (other : b ≤ total vs (fun _ => (1:R)) - total xs (fun _ => (1:R))) :
    b ≤ 2 * total vs (fun v => (indicator xs v - m) * (indicator xs v - m)) := by
  rw [norm_identity vs xs m allV unique nodup]
  have s := OrderedRing.mul_le_mul_of_nonneg_left side (OrderedRing.sq_nonneg (a := 1-m))
  have t := OrderedRing.mul_le_mul_of_nonneg_left other (OrderedRing.sq_nonneg (a := m))
  have h := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := 2*m-1)) (show 0 ≤ b by grind)
  grind

/-- The walk has norm at most three quarters on the mean-zero subspace
    in the quadratic form sense. -/
def Gap (vs : List V) (P : (V → R) → V → R) : Prop :=
  ∀ x : V → R, total vs x = 0 →
    total vs (fun v => x v * x v) ≤ 4 * total vs (fun v => x v * (x v - P x v))

/-- A constant shift of the input gives the same shift of the output. -/
def Shift (P : (V → R) → V → R) : Prop :=
  ∀ x : V → R, ∀ a v, P (fun u => x u - a) v = P x v - a

/-- Escape inequality for any balanced divergence of the given form. -/
theorem escape (vs xs : List V) (d : V → R) (P : (V → R) → V → R)
    (b m : R) (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (nodup : xs.Nodup)
    (bal : total vs d = 0)
    (data : ∀ v, d v = indicator xs v - P (indicator xs) v)
    (shift : Shift P) (gap : Gap vs P)
    (mean : m * total vs (fun _ => (1:R)) = total xs (fun _ => (1:R)))
    (bpos : 0 < b) (side : b ≤ total xs (fun _ => (1:R)))
    (other : b ≤ total vs (fun _ => (1:R)) - total xs (fun _ => (1:R))) :
    b ≤ 8 * total xs d := by
  have low := norm_lower vs xs m b allV unique nodup bpos side other
  have high := gap _ (centered vs xs m allV unique nodup mean)
  have same : (fun v => (indicator xs v - m) *
      ((indicator xs v - m) - P (fun u => indicator xs u - m) v)) =
      fun v => (indicator xs v - m) * d v := by
    funext v
    rw [shift (indicator xs) m v, data v]
    grind
  rw [same, center_outflow vs xs m d allV unique nodup bal] at high
  grind

variable [DecidableLE R]

/-- Convert the escape bound to the normalization in Current.result.
    The relation H c(δU) = 2 A phi b follows from the final scale H/(2A)
    and phi being the expansion of the competing cut U. -/
theorem fast_bound (vs : List V) (es : List E) (U : Cut V R) (c : E → R)
    (src dst : E → V) (d : V → R) (P : (V → R) → V → R) (H A phi b m : R)
    (allV : ∀ v, v ∈ vs) (unique : vs.Nodup) (st : Normal es c src dst U)
    (bal : total vs d = 0)
    (data : ∀ v, d v = indicator U.side v - P (indicator U.side) v)
    (shift : Shift P) (gap : Gap vs P)
    (mean : m * total vs (fun _ => (1:R)) = total U.side (fun _ => (1:R)))
    (bpos : 0 < b) (side : b ≤ total U.side (fun _ => (1:R)))
    (other : b ≤ total vs (fun _ => (1:R)) - total U.side (fun _ => (1:R)))
    (rel : H * capacity es c src dst U = 2 * A * phi * b) (scale : 0 ≤ 16 * A * phi) :
    H ≤ 16 * A * phi * U.eval d := by
  have out := escape vs U.side d P b m allV unique st.nodup bal data shift gap mean bpos side other
  have coeff : 0 ≤ 2 * A * phi := by grind
  have bound := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_left out coeff) st.pos
  rw [← rel] at bound
  have norm : U.invCap * (H * capacity es c src dst U) = H := by
    have := st.unit
    grind
  rw [norm] at bound
  unfold Cut.eval
  grind

end UniformCut.Escape
