import GraphAlgorithms.ChooseWork
import UniformCut.Score
import UniformCut.SingletonCalls
import UniformCut.Results

/-! The reference policy on a weighted graph. The comparison quantifies over
all nontrivial finite sets, independently of their enumeration. -/
namespace UniformCut.RAM
open GraphAlgorithms Sides Observed MeasureTheory
noncomputable section

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

/-- With positive weights, connectivity says exactly that no nontrivial cut is free. -/
theorem connected_iff (loopfree : ∀ e, G.src e ≠ G.dst e) (pos : ∀ e, 0 < G.weight e) :
    Network.Connected (List.finRange m) G.src G.dst ↔
      ∀ S, Cut.Valid S → 0 < Cut.capacity G S := by
  constructor
  · intro conn S hS
    simpa only [cost_eq, side_toFinset] using
      cost_pos (graph G loopfree) conn pos (side S hS)
  · intro positive p closed i hi j
    classical
    by_contra hj
    let S := Finset.univ.filter p
    have validS : Cut.Valid S := by
      refine ⟨Finset.card_pos.mpr ⟨i, by simp [S, hi]⟩, ?_⟩
      have sub : S ⊂ Finset.univ :=
        ⟨Finset.subset_univ _, fun h => hj (Finset.mem_filter.mp (h (Finset.mem_univ j))).2⟩
      simpa using Finset.card_lt_card sub
    have zero : Cut.capacity G S = 0 := by
      refine Finset.sum_eq_zero fun e _ => ite_eq_left ?_
      simpa [S] using closed e (List.mem_finRange e)
    exact (positive S validS).ne' zero

/-- Uniform demand 1/n for each unordered pair. -/
def sparsity (S : Finset (Fin n)) : ℝ :=
  Cut.capacity G S * n / (S.card * ((n:ℝ) - S.card))

theorem sparsity_eq (S : Side ℝ (List.finRange n)) :
    RealCut.sparsity (List.finRange n) (List.finRange m) G.weight G.src G.dst S =
      sparsity G S.val.toFinset := by
  simp only [RealCut.sparsity, sparsity, cost_eq, count, RealCut.count_list,
    List.length_finRange, List.toFinset_card_of_nodup S.property.1]

/-- The same side must meet both guarantees against every competitor. -/
def Approximation (S : Finset (Fin n)) : Prop :=
  let C := RealCut.loss (List.finRange n)
  Cut.Valid S ∧ ∀ T, Cut.Valid T →
    Cut.expansion G S ≤ C * Cut.expansion G T ∧
    sparsity G S ≤ 2 * C * sparsity G T

theorem accurate_iff (S : Side ℝ (List.finRange n)) :
    RealCut.Accurate (List.finRange n) (List.finRange m) G.src G.dst G.weight S ↔
      Approximation G S.val.toFinset := by
  simp only [RealCut.Accurate, value_eq, sparsity_eq]
  constructor
  · intro h
    refine ⟨valid S, fun T hT => ?_⟩
    simpa only [side_toFinset] using h (side T hT)
  · exact fun h T => h.2 _ (valid T)

/-- Keep timeouts visible. Compare a completed run with the fallback
using the original capacities, then discard the order of the list. -/
def answer (F : Side ℝ (List.finRange n)) (out : Option (Side ℝ (List.finRange n))) :
    Option (Finset (Fin n)) :=
  out.map fun Z =>
    (Clipping.choose (List.finRange n) (List.finRange m) G.src G.dst G.weight Z F).val.toFinset

open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic

/-- Include the comparison in the agreement with the returned set. Both
side indicators are inputs, as is the original edge list. -/
def Compared (F : Side ℝ (List.finRange n)) (out : Option (Side ℝ (List.finRange n))) : Prop :=
  ∀ Z, out = some Z → ∀ w, Cslib.WordRAM.logWidth 8 (n+m+1) ≤ w →
    ∃ S, answer G F out = some S ∧
      ∃ j, ExecutesSlice (M := real) w (Cut.compareSides.program 16)
        (.initList (.inl 0) (Cut.contestEnc.encode
          ⟨n,m,G,Z.val.toFinset,F.val.toFinset⟩))
        (vectorEnc.encode (List.ofFn (Cut.indicator S))) j ∧ j ≤ 34*m+26*n+81

theorem compared (F : Side ℝ (List.finRange n)) (out : Option (Side ℝ (List.finRange n))) :
    Compared G F out := by
  intro Z h w wide
  refine ⟨Cut.winner G Z.val.toFinset F.val.toFinset,?_,Cut.contestTime
    ⟨n,m,G,Z.val.toFinset,F.val.toFinset⟩ wide⟩
  rw [answer,h,Option.map_some,Clipping.choose,value_eq,value_eq,Cut.winner]
  split <;> rfl

/-- The policy is the rounded-tape singleton controller. The failure event
includes timeout and either approximation failing on the original graph.
The calls include the dense solve route with supplied walk plans and
draws, followed on success by comparison with the original capacities. -/
theorem reference (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (c : ℕ) :
    let vs := List.finRange n
    let es := List.finRange m
    let K := RealCut.singletonK vs es
    let r := Work.precision n 13 c
    limit es vs K ≤ 5 * n^39 ∧
    ∃ t F i out, Clipping.Certificate vs es G.src G.dst G.weight t F ∧
      Tape.Produced (graph G loopfree) (Clipping.clip vs es t G.weight) vs
        (RealCut.singleton vs (by simp [vs, hn])) K i (72*r) (6*r) (Work.tolerance r) out ∧
      Game.SingletonCalls (graph G loopfree) (by simp [hn]) (Clipping.clip vs es t G.weight)
        i c out ∧
      (∀ z, Compared G F (out z)) ∧
      (tapeLaw (drawLaw (Fin n) Cauchy.law)).real
        {z | ¬ ∃ S, answer G F (out z) = some S ∧ Approximation G S} ≤ ((n:ℝ)^c)⁻¹ := by
  obtain ⟨t,F,cert,calls,i,out,_,_,produced,risk⟩ := Work.reference (graph G loopfree)
    (by simpa using hn) ((connected_iff G loopfree pos).mpr connected) pos
    (by simpa using density) c
  simp only [List.length_finRange] at calls produced risk
  refine ⟨calls, t, F, i, out, cert, produced, ?_, fun z => compared G F (out z), (measureReal_mono ?_).trans risk⟩
  · apply Game.singleton_calls (by simpa) density calls
    simpa only [List.length_finRange] using produced
  intro z bad
  left
  rintro ⟨Z, hz, good⟩
  exact bad ⟨_, by rw [answer, hz]; rfl, (accurate_iff G _).mp good⟩

end
end UniformCut.RAM
