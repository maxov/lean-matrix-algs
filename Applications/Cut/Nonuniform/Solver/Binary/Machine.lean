import Applications.Cut.Nonuniform.Solver.Binary.Request
import Computation.Bits.Sampling

/-! Solver, fair bits and cut rounding on one probabilistic Turing
machine. Success concerns the encoded output of that machine. -/
namespace SC.Solver.Request
open Cslib BitComplexity.Binary

noncomputable def law (a : Request) : PMF (List Bool) :=
  (BitString.uniformList a.budget).map fun w => output (report (a,w))

def good (a : Request) : Set (List Bool) :=
  {v | ∃ S : Finset (Fin a.n), v = output (bits S) ∧
    achieves a.C a.D (2 * sdpValue (realWeights a.C) (realWeights a.D)) S}

theorem bits_injective {n : ℕ} : Function.Injective (@bits n) := by
  intro S T h
  have eq := List.ofFn_injective h
  ext i
  have hi := congrFun eq i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht] at hi ⊢

theorem good_iff (a : Request) (w : List Bool) :
    output (report (a,w)) ∈ a.good ↔
    achieves a.C a.D (2 * sdpValue (realWeights a.C) (realWeights a.D)) (a.cut w) := by
  constructor
  · rintro ⟨S,h,ok⟩
    have eq : a.cut w = S := bits_injective (output.injective h)
    rwa [eq]
  · exact fun ok => ⟨_,rfl,ok⟩

theorem success_probability (a : Request)
    (hc : ∀ i j, 0 ≤ a.C i j) (hd : ∀ i j, 0 ≤ a.D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < a.D i j) :
    1 - (1/2:ℝ)^a.t ≤ (a.law.toOuterMeasure a.good).toReal := by
  have h := Tapes.distribution (le_refl a.budget) (m := 67108864*a.t)
    (n := tapeLength (point a.C a.D)) fun w =>
      achieves a.C a.D (2 * sdpValue (realWeights a.C) (realWeights a.D))
        (run a.C a.D (point a.C a.D) w)
  rw [PMF.toOuterMeasure_map_apply] at h
  rw [law,PMF.toOuterMeasure_map_apply]
  refine (success _ _ hc hd hD a.t).trans_eq (h.symm.trans ?_)
  congr 2
  exact Set.ext fun w => (good_iff a w).symm

/-- No solver witness, entry bound, random seed or free transfer is
assumed. The halting and space guarantees hold even for signed inputs. -/
theorem machine :
    SamplesInPolyTime law input ∧
    ∀ a : Request, (∀ i j, 0 ≤ a.C i j) → (∀ i j, 0 ≤ a.D i j) →
      (∃ i j, i ≠ j ∧ 0 < a.D i j) →
      1 - (1/2:ℝ)^a.t ≤ (a.law.toOuterMeasure a.good).toReal :=
  ⟨sample_polyTime compute.1 compute.2,success_probability⟩

end SC.Solver.Request
