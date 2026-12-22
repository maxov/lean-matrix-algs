module
public import Algorithms.Machine.Record.Fold
public import Algorithms.Machine.Algebraic.Vector

/-! Fold a stream of variable-length records, paying each record's own cost.
The body advances the cursor and preserves the unconsumed suffix. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q : ℕ} {s : Data (model K less) r} {ptr stop : Fin r}
    {α β : Type*} {enc : α → List (ℕ ⊕ K)} {xs : List α} {init : β}
    {body : Code (model K less) r}

private theorem fold_loop
    (Run : Code (model K less) r → Data (model K less) r → Data (model K less) r → ℕ → Prop)
    (exit : ∀ d, (belowLength ptr stop).eval w d = some false →
      Run (.loop (belowLength ptr stop) body) d d 2)
    (iter : ∀ d u v i j, (belowLength ptr stop).eval w d = some true →
      Run body d u i → Run (.loop (belowLength ptr stop) body) u v j →
      Run (.loop (belowLength ptr stop) body) d v (i+j+2))
    (f : β → α → β) (cost : α → ℕ)
    (I : ℕ → β → Data (model K less) r → Prop)
    (pos : ∀ x, 0 < (enc x).length)
    (header : ∀ i a d, I i a d → d.regs ptr = .inl i ∧ d.regs stop = .inl q)
    (step : ∀ x ∈ xs, ∀ i a d, I i a d → OutputsSlice d.mem i (enc x) → i+(enc x).length ≤ q →
      ∃ e, Run body d e (cost x) ∧ I (i+(enc x).length) (f a x) e ∧
        ∀ j, i+(enc x).length ≤ j → j < q → e.mem j = d.mem j)
    (fit : q < 2^w) (endAt : p+(xs.flatMap enc).length = q)
    (start : I p init s) (src : OutputsSlice s.mem p (xs.flatMap enc)) :
    ∃ t, Run (.loop (belowLength ptr stop) body) s t
      ((xs.map (fun x => cost x+2)).sum+2) ∧ I q (xs.foldl f init) t := by
  induction xs generalizing p init s with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,Nat.add_zero] at endAt
    subst p
    obtain ⟨atPtr,limit⟩ := header _ _ _ start
    exact ⟨s,exit s ((wordLt_eval fit fit atPtr limit).trans (by simp)),start⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,← Nat.add_assoc] at endAt
    rw [List.flatMap_cons] at src
    obtain ⟨a,b⟩ := splitCells src
    obtain ⟨atPtr,limit⟩ := header _ _ _ start
    have := pos x
    obtain ⟨e,run,next,mem⟩ := step x List.mem_cons_self p init s start a (by omega)
    obtain ⟨t,rest,out⟩ := ih (fun y hy => step y (List.mem_cons_of_mem x hy)) endAt next (keepSlice b (fun j lo hi => mem j lo (by omega)))
    rw [List.map_cons,List.sum_cons,show cost x+2+(xs.map (fun x => cost x+2)).sum+2 =
      cost x+((xs.map (fun x => cost x+2)).sum+2)+2 by omega]
    exact ⟨_,iter _ _ _ _ _ ((belowLength_eval fit (by omega : p ≤ q) atPtr limit).trans
      (congrArg some (decide_eq_true (by omega)))) run rest,out⟩

theorem fold_spec (f : β → α → β) (cost : α → ℕ)
    (I : ℕ → β → Data (model K less) r → Prop)
    (pos : ∀ x, 0 < (enc x).length)
    (header : ∀ i a d, I i a d → d.regs ptr = .inl i ∧ d.regs stop = .inl q)
    (step : ∀ x i a d, I i a d → OutputsSlice d.mem i (enc x) → i+(enc x).length ≤ q →
      ∃ e, Exec w body d e (cost x) ∧ I (i+(enc x).length) (f a x) e ∧
        ∀ j, i+(enc x).length ≤ j → j < q → e.mem j = d.mem j)
    (fit : q < 2^w) (endAt : p+(xs.flatMap enc).length = q)
    (start : I p init s) (src : OutputsSlice s.mem p (xs.flatMap enc)) :
    ∃ t, Exec w (.loop (belowLength ptr stop) body) s t
      ((xs.map (fun x => cost x+2)).sum+2) ∧ I q (xs.foldl f init) t :=
  fold_loop (body := body) (Exec w) (fun _ no => .loop_exit no)
    (fun _ _ _ _ _ yes => .loop_iter yes) f cost I pos header (fun x _ => step x)
    fit endAt start src

theorem foldWithin_spec (f : β → α → β) (cost : α → ℕ)
    (I : ℕ → β → Data (model K less) r → Prop)
    (pos : ∀ x, 0 < (enc x).length)
    (header : ∀ i a d, I i a d → d.regs ptr = .inl i ∧ d.regs stop = .inl q)
    (step : ∀ x ∈ xs, ∀ i a d, I i a d → OutputsSlice d.mem i (enc x) → i+(enc x).length ≤ q →
      ∃ e, ExecWithin w body d e (cost x) ∧ I (i+(enc x).length) (f a x) e ∧
        ∀ j, i+(enc x).length ≤ j → j < q → e.mem j = d.mem j)
    (fit : q < 2^w) (endAt : p+(xs.flatMap enc).length = q)
    (start : I p init s) (src : OutputsSlice s.mem p (xs.flatMap enc)) :
    ∃ t, ExecWithin w (.loop (belowLength ptr stop) body) s t
      ((xs.map (fun x => cost x+2)).sum+2) ∧ I q (xs.foldl f init) t :=
  fold_loop (body := body) (ExecWithin w) (fun _ no => .loop_exit no)
    (fun _ _ _ _ _ yes => .loop_iter yes) f cost I pos header step fit endAt start src

end RAMLib.Algebraic.Record
