import Applications.Cut.Uniform.Trials.Theory.Finite
import Applications.Cut.Uniform.Complexity.Theory.Capped

/-! A fresh fair-bit batch after a walk has been chosen. On a good
outcome there is a safe original draw with exactly the observed codes. -/
noncomputable section
namespace UniformCut.Grid
open Work Observed MeasureTheory
variable {n m : ℕ} {src dst : Fin m → Fin n} {u : Fin m → ℝ}
  {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def rounded (m r : ℕ) := snap (List.finRange n) (72*r)
  (Tape.accuracy (List.finRange n) (List.finRange m) (tolerance r))

def fresh (n m r : ℕ) : SC.DrawLaw (Draw (Fin n)) :=
  .sampled (fun b => rounded m r (sample n m r 1 r b 0))

def Safe {G : Graph vs es src dst} (s : Plan G) (r : ℕ) (z : Draw (Fin n)) :=
  ∃ d, ¬ Unsafe s (batch (Fin n) r) d ∧ ¬ Oversized (batch (Fin n) r) (cap r) d ∧
    z = rounded m r d

theorem fresh_risk (g : Graph vs es src dst) (hn : 2 ≤ n)
    (cert : Clipping.Certificate vs es src dst u t F) (d c : ℕ) (s : Plan g) :
    let r := precision n d c
    (fresh n m r).mean (fun z => SC.miss (Safe s r z)) ≤ 5*share r := by
  intro r
  let μ := drawLaw (Fin n) Cauchy.law
  let bad := {z | Unsafe s (batch (Fin n) r) z ∨ Oversized (batch (Fin n) r) (cap r) z}
  have len : 2 ≤ (vs).length := by simpa using hn
  have risk : μ.real bad ≤ 4*share r := by
    simpa only [List.length_finRange] using risk_per_call g len cert d c s
  have ev : MeasurePreserving (fun z => z 0) (tapeLaw μ) μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0
  have pre := Measure.le_map_apply (μ:=tapeLaw μ) ev.measurable.aemeasurable bad
  rw [ev.map_eq] at pre
  refine (sample_risk n m r 1 r (fun a => Safe s r (rounded m r (a 0)))).trans ?_
  rw [show 5*share r = 4*share r + 1/2^r by unfold share; rw [one_div]; ring]
  apply add_le_add_left
  refine (measureReal_mono ?_).trans ((ENNReal.toReal_mono (measure_ne_top μ _) pre).trans risk)
  intro z no
  by_contra h
  change ¬ (Unsafe s _ (z 0) ∨ Oversized _ _ (z 0)) at h
  have safe := not_or.mp h
  have ok : ¬ Huge (Fin n) 1 r z := by
    rintro ⟨i,hi,big⟩
    exact safe.2 (by rwa [show i = 0 by omega] at big)
  have small : SmallCodes vs es r 1 z :=
    codes len cert (by simpa using precision_ge n d c) z ok
  exact no ⟨z 0,safe.1,safe.2,read_snap small le_rfl (Nat.zero_lt_one)⟩

end UniformCut.Grid
