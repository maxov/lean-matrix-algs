module

public import Algorithms.Machine.Randomness.Sampling.Tape
public import Algorithms.Machine.Algebraic.Function

/-!
# A fair-bit supplier on a shared word buffer

The WordRAM addresses the buffer from zero. A GenericRAM reader sees those
same words after its own immutable input prefix. This is a shared-memory
interface between two machines. The port exposes words as tagged words.
No decoding of an abstract sample or copying of the buffer occurs.
-/
@[expose] public section
namespace RAMLib.Tape
open Cslib GenericRAM GenericRAM.Algebraic

variable {n w r : ℕ} {s t : WordRAM.Data 7}

def run (w n : ℕ) (s : WordRAM.Data 7) : ProbComp (WordRAM.RandCfg 7) :=
  WordRAM.runRand w (generate.program 0) (6*n+7) (.running ⟨0,s⟩)

def samples (w n : ℕ) (s : WordRAM.Data 7) := observe n <$> run w n s

theorem fair (zero : s.regs 0 = 0) (size : s.mem 0 = n) (fits : WordRAM.Fits w (1+n)) :
    (samples w n s).eval = BitString.uniformList n := by
  unfold samples
  rw [ProbComp.eval_map]
  exact (supply zero size fits).2.2.2

noncomputable def shared (front : List (ℕ ⊕ ℝ)) (t : WordRAM.Data 7) : Data real r :=
  ⟨fun _ => .inl 0,fun j => if h : j < front.length then front[j] else .inl (t.mem (j-front.length))⟩

/-- Cellwise agreement includes the length word, including for a zero-bit tape. -/
theorem shared_slice (front : List (ℕ ⊕ ℝ)) (size : s.mem 0 = n) (h : filled s n t) :
    OutputsSlice (shared (r := r) front t).mem 0
      (front ++ (encList encBool : ValueEncoding real (List Bool)).encode (bits n t)) := by
  have layout : (encList encBool : ValueEncoding real (List Bool)).encode (bits n t) =
      .inl n :: List.ofFn (fun i => Sum.inl (β := ℝ) (WordRAM.bitsAt t.mem 1 n i).toNat) := by
    rw [encList_encode,bits,List.length_ofFn]
    rw [show (encBool : ValueEncoding real Bool).encode =
      (fun b => [Sum.inl (β := ℝ) b.toNat]) from funext encBool_encode]
    rw [← List.map_eq_flatMap,List.map_ofFn]
    rfl
  rw [layout]
  intro j hj
  rw [zero_add]
  by_cases early : j < front.length
  · rw [List.getElem_append_left early]
    simp [shared,early]
  rw [List.getElem_append_right (Nat.le_of_not_gt early)]
  simp only [shared,dite_eq_right early]
  simp only [List.length_append,List.length_cons,List.length_ofFn] at hj
  suffices ∀ i (hi : i < n+1), Sum.inl (t.mem i) =
      (.inl n :: List.ofFn (fun l => Sum.inl (β := ℝ) (WordRAM.bitsAt t.mem 1 n l).toNat))[i]'(by
        simp only [List.length_cons,List.length_ofFn]; exact hi) from this _ (by omega)
  intro i ok
  cases i with
  | zero => simp [h.2.1,size]
  | succ i =>
    have hi : i < n := by omega
    rw [List.getElem_cons_succ,List.getElem_ofFn]
    exact congrArg Sum.inl ((congrArg t.mem (Nat.add_comm i 1)).trans (h.2.2.1 ⟨i,hi⟩))

/-- Every positive-probability supplier outcome is a usable input, on the
actual final memory of a halted execution. -/
theorem delivered (front : List (ℕ ⊕ ℝ)) (zero : s.regs 0 = 0) (size : s.mem 0 = n)
    (fits : WordRAM.Fits w (1+n)) {cfg : WordRAM.RandCfg 7} (hc : cfg ∈ (run w n s).support) :
    ∃ t, cfg = .halted 0 t ∧ filled s n t ∧ (observe n cfg).length = n ∧
      OutputsSlice (shared (r := r) front t).mem 0
        (front ++ (encList encBool : ValueEncoding real (List Bool)).encode (observe n cfg)) := by
  obtain ⟨t,rfl,h⟩ := (supply zero size fits).2.2.1 cfg hc
  exact ⟨t,rfl,h,List.length_ofFn,shared_slice front size h⟩

end RAMLib.Tape
