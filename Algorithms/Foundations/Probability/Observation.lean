module
public import Algorithms.Foundations.Probability.Adaptive
public import Algorithms.Foundations.Probability.Weighted
public import Algorithms.Foundations.Probability.Uniform
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-! Sample the finite observation of an arbitrary probability measure
from a fixed fair-bit prefix. This is a reference law using the exact
masses of the fibres. Its implementation cost depends on the observation. -/
@[expose] public section
noncomputable section
namespace RAMLib.Random.Observation
open MeasureTheory Finset
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → α) (meas : ∀ i, MeasurableSet {x | f x = i})

def weight (i : Fin (Fintype.card α)) := μ.real {x | f x = (Fintype.equivFin α).symm i}

theorem total (meas : ∀ i, MeasurableSet {x | f x = i}) :
    ∑ i, weight μ f i = 1 := by
  let e := (Fintype.equivFin α).symm
  let A := fun i => {x | f x = e i}
  have dis : Pairwise (Function.onFun Disjoint A) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ a b => ne (e.injective (Eq.trans (Eq.symm a) b))
  have all : (⋃ i, A i) = Set.univ := by
    ext x
    simp [A,e,Equiv.eq_symm_apply]
  rw [← probReal_univ (μ := μ),← all,measureReal_iUnion_fintype dis (fun i => meas _)]
  rfl

def bins := weighted (weight μ f) (fun _ => measureReal_nonneg)
  (show 0 < ∑ i, weight μ f i by rw [total μ f meas]; exact zero_lt_one)

def sample {b : ℕ} (bits : Bits b) :=
  (Fintype.equivFin α).symm ((bins μ f meas).draw (binary b bits))

theorem risk (b : ℕ) (ok : α → Prop) :
    mean (fun t : Bits b => miss (ok (sample μ f meas t))) ≤
      μ.real {x | ¬ ok (f x)} + Fintype.card α * (2 / (2:ℝ)^b) := by
  classical
  let e := (Fintype.equivFin α).symm
  let A := fun i => {x | f x = e i}
  let bad := univ.filter fun i => ¬ ok (e i)
  have dis : (↑bad : Set _).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ a c => ne (e.injective (Eq.trans (Eq.symm a) c))
  have event : (⋃ i ∈ bad, A i) = {x | ¬ ok (f x)} := by
    ext x
    simp [A,bad,Equiv.eq_symm_apply,e]
  let loss := fun i => miss (ok (e i))
  have h := ((bins μ f meas).covers (Nat.two_pow_pos b)).test loss
    (fun i => by unfold loss miss; split <;> simp)
    (fun i => by unfold loss miss; split <;> simp)
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  refine (mean_equiv (binary b) (g := fun j => loss ((bins μ f meas).draw j))
    (fun _ => rfl)).le.trans (h.trans ?_)
  rw [← event,measureReal_biUnion_finset dis (fun i _ => meas _)]
  apply add_le_add_left
  unfold bad
  rw [sum_filter]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [bins,weighted_width,total μ f meas,div_one]
  by_cases good : ok (e i) <;> simp [loss,miss,good,weight,A,show (Fintype.equivFin α).symm = e from rfl]

end RAMLib.Random.Observation

/-- Push a finite uniform source through a sampler for an adaptive client. -/
def SC.DrawLaw.sampled {α Ω : Type} [Fintype α] [Nonempty α] (sample : α → Ω) :
    SC.DrawLaw Ω where
  mean f := RAMLib.Random.mean fun x => f (sample x)
  mono h := RAMLib.Random.mean_mono fun x => h (sample x)
  add _ _ := RAMLib.Random.mean_add _ _
  const c := RAMLib.Random.mean_const c
