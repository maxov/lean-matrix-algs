module
public import Algorithms.Foundations.Probability.ProductObservation
public import Algorithms.Foundations.Probability.InverseCDF
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Positivity

/-! Approximate inverse sampling for a rounded scalar observation.
The first and last bins include their unbounded tails. The algorithm
needs only the internal CDF values at the mesh boundaries. -/
@[expose] public section
namespace RAMLib.Random.Quantized
noncomputable section
open MeasureTheory Observation
variable {d R : ℕ} (hd : 0 < d) (a : ℤ) (h : ℝ)

def clamp (z : ℤ) : Fin d := ⟨min (z+a).toNat (d-1), by omega⟩

theorem clamp_val {z : ℤ} (lo : 0 ≤ z+a) (hi : z+a < d) :
    ((clamp hd a z).val : ℤ) = z+a := by
  simp only [clamp]
  omega

def code (x : ℝ) : Fin d := clamp hd a ⌊x / h⌋

theorem measurable : Measurable (code hd a h) := by
  have m : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable fun x => by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
  exact (measurable_of_countable (clamp hd a)).comp (m.comp (measurable_id.div_const h))

theorem fibers (i : Fin d) : MeasurableSet {x | code hd a h x = i} :=
  measurable hd a h (measurableSet_singleton i)

def boundary (i : ℕ) := ((i:ℝ) - a)*h

theorem below (pos : 0 < h) {i : ℕ} (lo : 0 < i) (hi : i < d) (x : ℝ) :
    (code hd a h x).val < i ↔ x < boundary a h i := by
  rw [boundary,← div_lt_iff₀ pos,← Int.cast_natCast,← Int.cast_sub,← Int.floor_lt]
  simp only [code,clamp]
  omega

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem lower_mass (pos : 0 < h) {i : ℕ} (lo : 0 < i) (hi : i < d) :
    cumulative (prob μ (code hd a h)) i = μ.real (Set.Iio (boundary a h i)) := by
  rw [cumulative,sum_event (fibers hd a h) (fun j => j.val < i)]
  congr 1
  exact Set.ext fun x => below hd a h pos lo hi x

theorem covers (hr : 0 < R) (pos : 0 < h) {f : ℝ → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (accuracy : ∀ x, |f x - μ.real (Set.Iio x)| ≤ ε) :
    Covers (InverseCDF.draw hd (f ∘ boundary a h) (R := R)) (prob μ (code hd a h))
      (d*(2*ε+2/(R:ℝ))) := by
  apply InverseCDF.covers (p := prob μ (code hd a h)) hd hr (fun _ => measureReal_nonneg)
    (prob_sum (fibers hd a h)) he
  intro i lo hi
  rw [lower_mass hd a h μ pos lo hi]
  exact accuracy _

end
end RAMLib.Random.Quantized
