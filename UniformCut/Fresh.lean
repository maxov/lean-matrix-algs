/-
A product law for the current state and fresh randomness lets us integrate
a bound proved at each fixed state. Union bounds then allow different
states at subsequent calls without any independence between calls.
-/
import UniformCut.Risk
import Mathlib.Probability.Moments.SubGaussian

noncomputable section
namespace UniformCut.Observed
open MeasureTheory

/-- Transfer a uniform bound over states to one call with a random state.
    The product law expresses the independence of the next draw. -/
theorem fresh_bound {Ω S D : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace D] {μ : Measure Ω} {ρ : Measure S} {ν : Measure D}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (Y : Ω → S × D) (law : μ.map Y = ρ.prod ν) (bad : Set (S × D))
    (meas : MeasurableSet bad) (δ : ℝ) (nn : 0 ≤ δ)
    (each : ∀ s, ν.real {d | (s,d) ∈ bad} ≤ δ) :
    μ.real {ω | Y ω ∈ bad} ≤ δ := by
  have ae : AEMeasurable Y μ := aemeasurable_of_map_neZero (by rw [law]; infer_instance)
  change (μ (Y ⁻¹' bad)).toReal ≤ δ
  rw [← Measure.map_apply_of_aemeasurable ae meas, law, Measure.prod_apply meas]
  apply ENNReal.toReal_le_of_le_ofReal nn
  calc
    _ ≤ ∫⁻ _s, ENNReal.ofReal δ ∂ρ := by
      apply lintegral_mono
      intro s
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top ν _) nn).mpr (each s)
    _ = ENNReal.ofReal δ := by simp

/-- Any failure implies at least one bad call. The bad events may overlap,
    and no conditional probability or independence hypothesis is needed. -/
theorem union_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : ℕ) (bad : ℕ → Set Ω) (δ : ℝ)
    (each : ∀ i, i < N → μ.real (bad i) ≤ δ) (fail : Set Ω)
    (safe : ∀ ω, (∀ i, i < N → ω ∉ bad i) → ω ∉ fail) :
    μ.real fail ≤ N * δ := by
  have sub : fail ⊆ ⋃ i ∈ Finset.range N, bad i := by
    intro ω failed
    by_contra outside
    apply safe ω _ failed
    intro i hi h
    exact outside (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, h⟩⟩)
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    (union_le N bad δ fun i hi => each i (Finset.mem_range.mp hi))

end UniformCut.Observed
