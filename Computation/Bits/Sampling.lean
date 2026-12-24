import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-! Polynomial time and space for a native probabilistic machine with an
input-dependent coin allocation and deterministic replay. -/
namespace BitComplexity.Binary
open Cslib Turing Turing.MultiTapeTM

variable {α β : Type} {e : α ↪ List Bool} {out : β ↪ List Bool}

/-- A single machine for all inputs. The time bound certifies halting on
every path. The space bound includes every prefix before halt. -/
def SamplesInPolyTime (law : α → PMF (List Bool)) (input : α ↪ List Bool) : Prop :=
  ∃ (time space : α → ℕ), PolyBounded (fun a => (input a).length) time ∧
    PolyBounded (fun a => (input a).length) space ∧
    ∃ (k : ℕ) (State : Type), Finite State ∧ ∃ M : MultiTapePTM k Bool State, ∀ a,
      (∀ final ∈ (ProbComp.eval (M.runClosedConfigFrom (time a)
        (M.initialConfig (input a)))).support, final.tapes.state = none) ∧
      ProbComp.eval (M.runClosed (time a) (input a)) = law a ∧
      M.toNTM.RunsInSpace (input a) (space a)

/-- Frame the input, compute the exact coin count, generate unbiased
bits and replay a deterministic algorithm. Both handoffs are charged. -/
theorem sample_polyTime {budget : α → ℕ} {f : α × List Bool → β}
    (hb : ComputableInPolyTime budget e encUnary)
    (hf : ComputableInPolyTime f (encProd e encBits) out) :
    SamplesInPolyTime (fun a =>
      (BitString.uniformList (budget a)).map fun w => out (f (a,w))) e := by
  let size a := (e a).length
  let width a := (delimit (e a)).length + budget a
  have hw : PolyBounded size width := by
    have h := hb.polyBounded
    simp only [width, length_delimit, size]
    growth_poly
  obtain ⟨tp,sp,htp,hsp,kp,P,fp,prep,hp⟩ := (ComputableInPolyTime.id'.prod hb).exists_bounds
  obtain ⟨tr,sr,htr,hsr,kr,R,fr,replay,hr⟩ := hf.exists_bounds
  let time a := 2 * tp (size a) + 4 + 2 * (width a + 1) + 4 + tr (width a)
  let temp a := (kr + 2) * (2 * max (sr (width a)) (width a + 2) + 1)
  let space a := (kr + 2 + kp + 2) * (2 * max (max (sp (size a)) (temp a)) (width a + 2) + 1)
  refine ⟨time,space,?_,?_,_,_,?_,MultiTapePTM.sampleAndReplay prep replay,?_⟩
  · change PolyBounded size time
    unfold time
    growth_poly
  · change PolyBounded size space
    unfold space temp
    growth_poly
  · infer_instance
  · intro a
    refine MultiTapePTM.comp_pairSampler_of_computesInTimeAndSpace prep replay
      (budget := budget a) (y := e a) (tr := tr (width a)) (sr := sr (width a))
      (f := fun w => out (f (a,w))) (hp a) ?_
    intro w eq
    simpa only [encProd_apply,encBits_apply,List.length_append,eq,width] using hr (a,w)

end BitComplexity.Binary
