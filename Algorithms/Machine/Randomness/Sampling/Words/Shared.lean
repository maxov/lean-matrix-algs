module
import Mathlib.Tactic.FinCases

public import Algorithms.Machine.Randomness.Sampling.Words.Supply
public import Algorithms.Machine.Algebraic.Function
public import Algorithms.Foundations.Probability.Finite
public import CslibFrontier.Languages.Probabilistic.ExpectReal

/-! A shared word buffer for an algebraic RAM. The initial memory
agrees with a deterministic prefix and the packed source in place.
Arbitrary real payoffs transfer to the actual random program. -/
@[expose] public section
namespace RAMLib.Words
open Cslib GenericRAM GenericRAM.Algebraic
noncomputable section
variable {p n b w r : ℕ} {x : State} (s : Source)

def shared (front : List (ℕ ⊕ ℝ)) (t : State) : Data real r :=
  Data.init (.inl 0) (fun i => if h : i < front.length then front[i] else .inl (t.mem i))

theorem front_slice (front : List (ℕ ⊕ ℝ)) (t : State) :
    OutputsSlice (shared (r := r) front t).mem 0 front := by
  intro j hj
  simp [shared,Data.init,hj]

theorem buffer_at {front : List (ℕ ⊕ ℝ)} (sep : front.length ≤ p)
    (h : Written p n b (start p n b) x) (i : Fin n) :
    (shared (r := r) front x).mem (p+i.val) = .inl (words p n b x i).val := by
  simp only [shared,Data.init,dite_eq_right (by omega : ¬p+i.val < front.length)]
  exact congrArg Sum.inl (written_at h i)

theorem payoff (fit : WordRAM.Fits w (p+n)) (wide : WordRAM.Fits w (2^b))
    (f : Buffer n b → ℝ) :
    (run s w p n b).expectReal (fun cfg => f (observe p n b cfg)) = Random.mean f := by
  rw [← ProbComp.expectReal_map,ProbComp.expectReal_eq_tsum,ProbComp.eval_map,
    (supply s fit wide).2.2.2,tsum_fintype]
  simp only [Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← Finset.mul_sum,Random.mean,div_eq_inv_mul]

def bitList (x : Buffer n 1) := List.ofFn fun i => finTwoEquiv (x i)

theorem fair (fit : WordRAM.Fits w (p+n)) (wide : WordRAM.Fits w (2^1)) :
    ((bitList ∘ observe p n 1) <$> run s w p n 1).eval = BitString.uniformList n := by
  rw [ProbComp.eval_map, ← PMF.map_comp,(supply s fit wide).2.2.2]
  let e : Buffer n 1 ≃ (Fin n → Bool) := Equiv.piCongrRight (fun _ => finTwoEquiv)
  unfold BitString.uniformList
  rw [← Probability.PMF.uniformOfFintype_map_equiv e,PMF.map_comp]
  rfl

theorem bit_slice (front : List (ℕ ⊕ ℝ)) (h : Written front.length n 1
    (start front.length n 1) x) :
    OutputsSlice (shared (r := r) front x).mem 0
      (front ++ List.ofFn (fun i => Sum.inl (finTwoEquiv (words front.length n 1 x i)).toNat)) := by
  intro j hj
  by_cases e : j < front.length
  · rw [List.getElem_append_left e]
    exact front_slice front x j e
  rw [List.getElem_append_right (by omega),List.getElem_ofFn]
  simp only [List.length_append,List.length_ofFn] at hj
  let i : Fin n := ⟨j-front.length,by omega⟩
  have eq : 0+j = front.length+i.val := by unfold i; dsimp; omega
  rw [eq,buffer_at le_rfl h]
  change Sum.inl (β := ℝ) (words front.length n 1 x i).val =
    .inl (finTwoEquiv (words front.length n 1 x i)).toNat
  generalize words front.length n 1 x i = u
  fin_cases u <;> rfl

end
end RAMLib.Words
