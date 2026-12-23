/-
  Measurability by rounding before the algorithm. A finite string of draws
  is reduced to countably many possible integer arrays. This allows
  arbitrary deterministic choices, even when their measurability on all
  real-valued inputs would be difficult to establish.
-/
import Applications.Cut.Uniform.Experiment.Theory.Draws

noncomputable section
namespace UniformCut.Grid
open Observed Spectral CutCertificate

variable {V S : Type}

def mesh (vs : List V) (ε : ℝ) := ε / ((vs.length:ℝ) + 1)

abbrev Code (V : Type) (q : ℕ) := (V → ℤ) × (Fin q → V → ℤ)

def encode (vs : List V) (q : ℕ) (ε : ℝ) (z : Draw V) : Code V q :=
  (fun i => ⌊z.1 i / mesh vs ε⌋, fun j i => ⌊z.2 j i / mesh vs ε⌋)

def decode (vs : List V) (q : ℕ) (ε : ℝ) (c : Code V q) : Draw V :=
  (fun i => (c.1 i : ℝ) * mesh vs ε,
   fun j i => if h : j < q then (c.2 ⟨j,h⟩ i : ℝ) * mesh vs ε else 0)

def snap (vs : List V) (q : ℕ) (ε : ℝ) (z : Draw V) : Draw V :=
  decode vs q ε (encode vs q ε z)

private theorem floor_meas : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable fun x => by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico

theorem measurable_encode (vs : List V) (q : ℕ) (ε : ℝ) :
    Measurable (encode vs q ε) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact floor_meas.comp (((measurable_pi_apply i).comp measurable_fst).div_const _)
  · apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    exact floor_meas.comp (((measurable_pi_apply i).comp
      ((measurable_pi_apply j.val).comp measurable_snd)).div_const _)

theorem measurable [Fintype V] [MeasurableSpace S] (vs : List V) (q : ℕ) (ε : ℝ)
    (f : Draw V → S) : Measurable (fun z => f (snap vs q ε z)) :=
  (measurable_of_countable (f ∘ decode vs q ε)).comp (measurable_encode vs q ε)

/-- Every function of the first N rounded draws is measurable. -/
theorem tape_measurable [Fintype V] [MeasurableSpace S] (vs : List V) (q : ℕ) (ε : ℝ)
    (N : ℕ) (f : (ℕ → Draw V) → S)
    (dep : ∀ d d', (∀ i, i < N → d i = d' i) → f d = f d') :
    Measurable (fun z : ℕ → Draw V => f (fun i => snap vs q ε (z i))) := by
  let zip := fun (z : ℕ → Draw V) (i : Fin N) => encode vs q ε (z i)
  let read := fun (c : Fin N → Code V q) (j : ℕ) =>
    if h : j < N then decode vs q ε (c ⟨j,h⟩) else (fun _ => 0,fun _ _ => 0)
  have m : Measurable zip :=
    Measurable.of_eval fun i => (measurable_encode vs q ε).comp (measurable_pi_apply _)
  have eq : (fun z : ℕ → Draw V => f (fun i => snap vs q ε (z i))) = (f ∘ read) ∘ zip := by
    funext z
    apply dep
    intro i hi
    simp only [read,dite_eq_left hi,zip,snap]
  rw [eq]
  exact (measurable_of_countable _).comp m

/-- The mesh leaves half the norm allowance for the numerical solve. -/
theorem rounded_error_half (vs : List V) {ε : ℝ} (h : 0 < ε) (u : V → ℝ) :
    let r := fun i => (⌊u i / mesh vs ε⌋ : ℝ) * mesh vs ε - u i
    dot vs r r ≤ (ε/2)^2 := by
  let δ := mesh vs ε
  have hp : 0 < δ := by unfold δ mesh; positivity
  have per (i : V) :
      ((⌊u i / δ⌋ : ℝ)*δ-u i) * ((⌊u i / δ⌋ : ℝ)*δ-u i) ≤ δ^2 := by
    have low := (le_div_iff₀ hp).mp (Int.floor_le (u i / δ))
    have high := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (u i / δ))
    have ge : -δ ≤ (⌊u i / δ⌋ : ℝ)*δ-u i := by linarith
    have le : (⌊u i / δ⌋ : ℝ)*δ-u i ≤ δ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ge)]
  refine (total_mono vs per).trans ?_
  rw [total_const,RealCut.count_list]
  have exactδ : δ * ((vs.length:ℝ)+1) = ε := div_mul_cancel₀ ε (by positivity)
  calc
    δ^2 * (vs.length:ℝ) ≤ δ^2 * (((vs.length:ℝ)+1)/2)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [sq_nonneg ((vs.length:ℝ)-1)]
    _ = (ε/2)^2 := by rw [←mul_pow,←mul_div_assoc,exactδ]

private theorem rounded_error (vs : List V) {ε : ℝ} (h : 0 < ε) (u : V → ℝ) :
    let r := fun i => (⌊u i / mesh vs ε⌋ : ℝ) * mesh vs ε - u i
    dot vs r r ≤ ε^2 :=
  (rounded_error_half vs h u).trans (by nlinarith [sq_nonneg ε])

theorem normal (vs : List V) (q : ℕ) {ε : ℝ} (h : 0 < ε) (z : Draw V) :
    let r := fun i => (snap vs q ε z).1 i - z.1 i
    dot vs r r ≤ ε^2 := rounded_error vs h z.1

theorem probe (vs : List V) (q : ℕ) {ε : ℝ} (h : 0 < ε) (z : Draw V) (j : ℕ) (hj : j < q) :
    let r := fun i => (snap vs q ε z).2 j i - z.2 j i
    dot vs r r ≤ ε^2 := by
  simp only [snap,decode,encode,dite_eq_left hj]
  exact rounded_error vs h (z.2 j)

end UniformCut.Grid
