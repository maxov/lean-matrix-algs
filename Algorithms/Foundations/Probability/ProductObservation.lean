module
public import Algorithms.Foundations.Probability.Observation
public import Mathlib.Probability.ProductMeasure

/-! Connect finite approximate samplers to coordinate observations of
a probability measure. This includes finite subsets of an infinite
sequence. The loss depends only on how many coordinates are read. -/
@[expose] public section
noncomputable section
namespace RAMLib.Random.Observation
open MeasureTheory Finset
variable {Ω Ω' ι α β : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {f : Ω → α} {g : Ω' → β}

def prob (μ : Measure Ω) (f : Ω → α) (i : α) := μ.real {x | f x = i}

theorem sum_event [Fintype α] (meas : ∀ i, MeasurableSet {x | f x = i}) (s : α → Prop)
    [DecidablePred s] :
    (∑ i, if s i then prob μ f i else 0) = μ.real {x | s (f x)} := by
  let A := fun i => {x | f x = i}
  let b := univ.filter s
  have dis : (↑b : Set _).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ a c => ne (Eq.trans (Eq.symm a) c)
  have event : (⋃ i ∈ b, A i) = {x | s (f x)} := by
    ext x
    simp [b,A]
  rw [← sum_filter,← event,measureReal_biUnion_finset dis (fun i _ => meas _)]
  rfl

theorem prob_sum [Fintype α] (meas : ∀ i, MeasurableSet {x | f x = i}) :
    ∑ i, prob μ f i = 1 := by
  simpa using sum_event (μ := μ) meas (fun _ => True)

theorem risk_of_covers {A : Type} [Fintype A] [Nonempty A] [Fintype α] [DecidableEq α]
    {sample : A → α} {ε : ℝ} (meas : ∀ i, MeasurableSet {x | f x = i})
    (h : Covers sample (prob μ f) ε) (ok : α → Prop) :
    mean (fun x => miss (ok (sample x))) ≤ μ.real {x | ¬ ok (f x)} + ε := by
  classical
  refine (h.test (fun i => miss (ok i)) (fun i => by unfold miss; split <;> simp)
    (fun i => by unfold miss; split <;> simp)).trans_eq ?_
  rw [← sum_event meas (fun i => ¬ok i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases e : ok i <;> simp [miss,e]

omit [IsProbabilityMeasure μ] in
theorem prob_pair (i : α × β) :
    prob (μ.prod ν) (fun z => (f z.1,g z.2)) i = prob μ f i.1 * prob ν g i.2 := by
  have eq : {z : Ω × Ω' | (f z.1,g z.2) = i} = {x | f x = i.1} ×ˢ {y | g y = i.2} := by
    cases i
    ext
    simp
  rw [prob,eq,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

theorem prob_coordinates {n : ℕ} (sel : Fin n ↪ ι)
    (meas : ∀ i, MeasurableSet {x | f x = i}) (t : Fin n → α) :
    prob (Measure.infinitePi (fun _ : ι => μ)) (fun x j => f (x (sel j))) t =
      ∏ i, prob μ f (t i) := by
  classical
  let A := Function.extend sel (fun i => {x | f x = t i}) (fun _ => ∅)
  have eq : {x : ι → Ω | (fun j => f (x (sel j))) = t} =
      Set.pi (↑(univ.image sel) : Set ι) A := by
    ext x
    simp [funext_iff,Set.mem_pi,A,sel.injective.extend_apply]
  have good : ∀ i ∈ univ.image sel, MeasurableSet (A i) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    unfold A
    rw [sel.injective.extend_apply]
    exact meas _
  rw [prob,eq,Measure.real,Measure.infinitePi_pi _ good,prod_image sel.injective.injOn,
    ENNReal.toReal_prod]
  simp only [A,sel.injective.extend_apply,prob,Measure.real]

end RAMLib.Random.Observation

namespace RAMLib.Random.Covers
open MeasureTheory Observation
variable {Ω Ω' ι α β A B : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {f : Ω → α} {g : Ω' → β} [Fintype A] [Fintype B] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {u : A → α} {v : B → β} {ε η : ℝ}

omit [IsProbabilityMeasure μ] in
theorem product (a : Covers u (prob μ f) ε) (b : Covers v (prob ν g) η)
    (he : 0 ≤ ε) (hz : 0 ≤ η) :
    Covers (fun x : A × B => (u x.1,v x.2)) (prob (μ.prod ν) (fun z => (f z.1,g z.2))) (ε+η) := by
  rw [show prob (μ.prod ν) (fun z => (f z.1,g z.2)) = _ from funext (prob_pair (μ := μ)
    (ν := ν) (f := f) (g := g))]
  exact a.pair b he hz

theorem coordinates {n : ℕ} (a : Covers u (prob μ f) ε) (he : 0 ≤ ε)
    (sel : Fin n ↪ ι) (meas : ∀ i, MeasurableSet {x | f x = i}) :
    Covers (fun x : Fin n → A => u ∘ x)
      (prob (Measure.infinitePi (fun _ : ι => μ)) (fun x j => f (x (sel j)))) (n*ε) := by
  rw [show prob (Measure.infinitePi (fun _ : ι => μ)) (fun x j => f (x (sel j))) = _
    from funext (prob_coordinates (μ := μ) sel meas)]
  exact a.batch he

end RAMLib.Random.Covers
