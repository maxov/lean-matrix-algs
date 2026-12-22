module
public import Algorithms.Machine.Randomness.Online.Run
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Tactic.SuppCases

/-! Prefix storage for Frontier random-word programs, including scratch
used during the fair-bit loop. Each instruction can write at most one
word. Halted configurations retain their memory. -/
@[expose] public section
namespace RAMLib.Online.WordSpace
open Cslib WordRAM
open scoped Randomized
noncomputable section
variable {r w : ℕ} {p : Program .standard r}

def data : RandCfg r → Option (Data r)
  | .running x => some x.data
  | .halted _ d => some d
  | .faulted => none

def Changed (x y : Data r) (n : ℕ) :=
  ∃ S : Finset ℕ, S.card ≤ n ∧ ∀ i ∉ S, y.mem i = x.mem i

theorem same {x y : Data r} {n : ℕ} (h : y.mem = x.mem) : Changed x y n :=
  ⟨∅,by simp,fun i _ => congrFun h i⟩

theorem op {x y : Data r} {o : Op .standard r} (h : o.eval w x = some y) : Changed x y 1 := by
  cases o with
  | store a b =>
    simp [Op.eval] at h
    subst y
    exact ⟨{x.regs a},by simp,fun i hi => Function.update_of_ne (by simpa using hi) _ _⟩
  | const => simp [Op.eval,Data.put] at h; rw [← h.2]; exact same rfl
  | alu =>
    simp [Op.eval,Data.put,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,rfl⟩ := h
    exact same rfl
  | _ => simp [Op.eval] at h; subst y; exact same rfl

theorem cpu (s : WordRAM.State r) (y : Data r)
    (e : data (RandCfg.ofOutcome s.data (WordRAM.step w p s)) = some y) :
    Changed s.data y 1 := by
  unfold WordRAM.step at e
  split at e
  · contradiction
  · split at e
    · next z h => change some z = some y at e; cases e; exact op h
    contradiction
  all_goals first | contradiction | change some s.data = some y at e; cases e; exact same rfl

theorem move {x z : RandCfg r} {y : Data r} (h : z ∈ (stepRand w p x).support)
    (e : data z = some y) : ∃ d, data x = some d ∧ Changed d y 1 := by
  cases x with
  | running s =>
    refine ⟨s.data,rfl,?_⟩
    rw [stepRand] at h
    split at h
    · split at h
      · supp_cases h
        simp [data] at e
        subst y; exact same rfl
      supp_cases h; contradiction
    supp_cases h
    exact cpu _ _ e
  | halted v d =>
    rw [stepRand_halted] at h
    supp_cases h
    simp [data] at e
    subst y; exact ⟨_,rfl,same rfl⟩
  | faulted => rw [stepRand_faulted] at h; supp_cases h; contradiction

theorem space {t : ℕ} {x z : RandCfg r} {y : Data r} (h : z ∈ (runRand w p t x).support)
    (e : data z = some y) : ∃ d, data x = some d ∧ Changed d y t := by
  induction t generalizing x with
  | zero => rw [runRand_zero] at h; supp_cases h; exact ⟨_,e,same rfl⟩
  | succ t ih =>
    rw [runRand_succ] at h
    supp_cases h with ⟨b,hb,tail⟩
    obtain ⟨d,hd,U,small,a⟩ := ih tail
    obtain ⟨c,hc,V,le,b⟩ := move hb hd
    refine ⟨c,hc,U ∪ V,(Finset.card_union_le U V).trans (by omega),?_⟩
    intro i hi
    simp only [Finset.mem_union,not_or] at hi
    exact (a i hi.1).trans (b i hi.2)

end
end RAMLib.Online.WordSpace
