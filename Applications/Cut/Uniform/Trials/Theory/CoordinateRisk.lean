import Applications.Cut.Uniform.Trials.Theory.Coordinates

/-! A fresh batch of independent scalar binary searches has the same
risk budget as the reference sampler over whole buffers. -/
noncomputable section
namespace UniformCut.Grid.Coordinates
open Work Observed MeasureTheory ProbabilityTheory RAMLib.Random
variable {n m r : ℕ} {f g : ℝ → ℝ}

def sample (m r : ℕ) (f g : ℝ → ℝ) (t : Batch n r (Word r)) : Batch n r (Digit r) :=
  (scalar n m r f ∘ t.1,fun j => scalar n m r g ∘ t.2 j)

def law (n m r : ℕ) (f g : ℝ → ℝ) : SC.DrawLaw (Draw (Fin n)) :=
  .sampled (fun x => decode (r := r) m (sample (n := n) m r f g x))

theorem batch_law (pos : 0 < step n m r) (hf : Approx (gaussianReal 0 1) r f)
    (hg : Approx Cauchy.law r g) :
    Covers (sample (n := n) m r f g)
      (Observation.prob (drawLaw (Fin n) Cauchy.law) (encode (n := n) m r))
      (n*(1/cap r) + ((72*r:ℕ):ℝ)*(n*(1/cap r))) := by
  have nn : 0 ≤ 1/cap r := by unfold cap; positivity
  have meas : ∀ i, MeasurableSet {x | observe n m r x = i} := Quantized.fibers _ _ _
  have first := (scalar_law pos hf).coordinates nn (Function.Embedding.refl (Fin n)) meas
  have second := (scalar_law pos hg).coordinates nn (Function.Embedding.refl (Fin n)) meas
  have row : Measurable (fun x : Fin n → ℝ => fun i => observe n m r (x i)) :=
    Measurable.of_eval fun i => (Quantized.measurable _ _ _).comp (measurable_pi_apply i)
  let idx : Fin (72*r) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have all := second.coordinates (by positivity) idx (fun i => row (measurableSet_singleton i))
  exact first.product all (by positivity) (by positivity)

theorem measurable_encode (m r : ℕ) :
    Measurable (encode (n := n) m r) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (Quantized.measurable _ _ _).comp
      ((measurable_pi_apply i).comp measurable_fst)
  exact Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (Quantized.measurable _ _ _).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply j.val).comp measurable_snd))

variable {src dst : Fin m → Fin n} {u : Fin m → ℝ}
  {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

theorem risk (G : Graph vs es src dst) (hn : 2 ≤ n)
    (cert : Clipping.Certificate vs es src dst u t F) (d c : ℕ) (s : Plan G)
    (hf : Approx (gaussianReal 0 1) (precision n d c) f)
    (hg : Approx Cauchy.law (precision n d c) g) :
    let r := precision n d c
    (law n m r f g).mean (fun z => SC.miss (Safe s r z)) ≤ 5*share r := by
  intro r
  have len : 2 ≤ (vs).length := by simpa using hn
  have pos : 0 < step n m r := by
    have np : 0 < Sides.count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
    have mp : 0 < Sides.count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
    have e := tol_pos r
    unfold step mesh Tape.accuracy Conditioning.probeDen Conditioning.wMax Conditioning.aMax
      Conditioning.cMax Conditioning.cDen Conditioning.spread
    positivity
  have size : 7 ≤ r := by
    have h := Nat.mul_le_mul (show 4 ≤ 3*d+c+4 by omega) (bits_two hn)
    unfold r precision
    omega
  have cost := size_per_call (precision_ge n d c) size
  let μ := drawLaw (Fin n) Cauchy.law
  let bad := {z | Unsafe s (batch (Fin n) r) z ∨ Oversized (batch (Fin n) r) (cap r) z}
  have orig : μ.real bad ≤ 4*share r := by
    simpa only [List.length_finRange] using risk_per_call G len cert d c s
  refine (Observation.risk_of_covers (fun i => measurable_encode m r (measurableSet_singleton i))
    (batch_law pos hf hg) (fun z => Safe s r (decode (r := r) m z))).trans ?_
  rw [show 5*share r = 4*share r + share r by ring]
  apply add_le_add
  · refine (measureReal_mono ?_).trans orig
    intro z no
    by_contra h
    change ¬ (Unsafe s _ z ∨ Oversized _ _ z) at h
    have safe := not_or.mp h
    have ok : ¬ Huge (Fin n) 1 r (fun _ => z) := fun ⟨_,_,big⟩ => safe.2 big
    have small : SmallCodes vs es r 1 (fun _ => z) :=
      codes len cert (by simpa using precision_ge n d c) _ ok
    exact no ⟨z,safe.1,safe.2,read_back z small⟩
  exact le_trans (le_of_eq (by ring)) cost

end UniformCut.Grid.Coordinates
