module
public import Algorithms.Machine.Record.Fold
public import Algorithms.Machine.Algebraic.Vector

/-! An in-place right scan over fixed-width records. An iteration replaces
the preceding record by its combination with the current accumulator.
The accumulated suffix remains readable. Scratch starts at a caller-supplied
address and does not need to be initialized. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p a b n : ℕ} {s : Data (model K less) r} {α : Type*}
    {body : Code (model K less) r} {test : Cond (model K less) r}

theorem scanr_frame (safe : ℕ → Prop) (low : ∀ j < a, safe j)
    (enc : α → List (ℕ ⊕ K)) (len : ∀ x, (enc x).length = n)
    (combine : α → α → α) (head : ℕ → ℕ → Data (model K less) r → Prop)
    (guard : ∀ i q d, head i q d → test.eval w d = some (decide (0 < i)))
    (step : ∀ i q d x y, head (i+1) (q+n) d → q+n+n ≤ a →
      OutputsSlice d.mem q (enc x) → OutputsSlice d.mem (q+n) (enc y) →
      ∃ e, ExecWithin w body d e b ∧ head i q e ∧ OutputsSlice e.mem q (enc (combine x y)) ∧
        ∀ j, safe j → j < q ∨ q+n ≤ j → e.mem j = d.mem j)
    (xs : List α) (z : α) (ready : head xs.length (p+xs.length*n) s)
    (room : p+xs.length*n+n ≤ a)
    (input : OutputsSlice s.mem p (xs.flatMap enc ++ enc z)) :
    ∃ t, ExecWithin w (.loop test body) s t (xs.length*(b+2)+2) ∧ head 0 p t ∧
      OutputsSlice t.mem p ((xs.scanr combine z).flatMap enc) ∧
      ∀ j, safe j → j < p ∨ p+xs.length*n ≤ j → t.mem j = s.mem j := by
  induction xs using List.reverseRecOn generalizing s z with
  | nil =>
    simp only [List.length_nil,zero_mul,add_zero] at ready ⊢
    exact ⟨s,Cslib.Program.ExecWithin.loop_exit (guard _ _ _ ready),ready,
      by simpa using input,fun _ _ _ => rfl⟩
  | append_singleton xs x ih =>
    simp only [List.length_append,List.length_singleton,Nat.succ_mul,← Nat.add_assoc] at ready room ⊢
    rw [List.flatMap_append,List.flatMap_singleton,List.append_assoc] at input
    obtain ⟨prior,pair⟩ := splitCells input
    rw [cells_length enc len] at pair
    obtain ⟨left,right⟩ := splitCells pair
    rw [len] at right
    obtain ⟨d,run,h,out,fr⟩ := step _ _ _ _ _ ready room left right
    have prev := keepSlice (other := d.mem) prior (by
      intro j _ lt
      rw [cells_length enc len] at lt
      exact fr j (low j (by omega)) (.inl lt))
    obtain ⟨t,tail,done,acc,keep⟩ := ih (combine x z) h (by omega)
      (joinSlices prev (by rw [cells_length enc len]; exact out))
    refine ⟨t,(Cslib.Program.ExecWithin.loop_iter (guard _ _ _ ready) run tail).mono (by omega),
      done,?_,fun j lt sep => (keep j lt (by omega)).trans (fr j lt (by omega))⟩
    rw [List.scanr_append,List.scanr_singleton,List.foldr_cons,List.foldr_nil,
      List.tail_cons,List.flatMap_append,List.flatMap_singleton]
    apply joinSlices acc
    rw [cells_length enc len,List.length_scanr,Nat.succ_mul,← Nat.add_assoc]
    apply keepSlice right
    intro j lo hi
    rw [len] at hi
    exact (keep j (low j (by omega)) (by omega)).trans (fr j (low j (by omega)) (.inr lo))

theorem scanr_spec (enc : α → List (ℕ ⊕ K)) (len : ∀ x, (enc x).length = n)
    (combine : α → α → α) (head : ℕ → ℕ → Data (model K less) r → Prop)
    (guard : ∀ i q d, head i q d → test.eval w d = some (decide (0 < i)))
    (step : ∀ i q d x y, head (i+1) (q+n) d → q+n+n ≤ a →
      OutputsSlice d.mem q (enc x) → OutputsSlice d.mem (q+n) (enc y) →
      ∃ e, ExecWithin w body d e b ∧ head i q e ∧ OutputsSlice e.mem q (enc (combine x y)) ∧
        ∀ j < a, j < q ∨ q+n ≤ j → e.mem j = d.mem j)
    (xs : List α) (z : α) (ready : head xs.length (p+xs.length*n) s)
    (room : p+xs.length*n+n ≤ a)
    (input : OutputsSlice s.mem p (xs.flatMap enc ++ enc z)) :
    ∃ t, ExecWithin w (.loop test body) s t (xs.length*(b+2)+2) ∧ head 0 p t ∧
      OutputsSlice t.mem p ((xs.scanr combine z).flatMap enc) ∧
      ∀ j < a, j < p ∨ p+xs.length*n ≤ j → t.mem j = s.mem j :=
  scanr_frame (fun j => j < a) (fun _ h => h) enc len combine head guard step xs z ready room input

end RAMLib.Algebraic.Record
