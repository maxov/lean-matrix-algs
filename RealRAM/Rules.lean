import RealRAM.Machine
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace RealRAM
noncomputable section
open Finset

abbrev Assertion := Mem → Prop

/-- Total correctness with a worst-case budget, for every matching memory,
including arbitrary contents of the scratch banks. -/
def Triple (p : Cmd) (P Q : Assertion) (T : ℕ) (e : Env := []) : Prop :=
  ∀ s, P s → Q (p.run e s).1 ∧ (p.run e s).2 ≤ T

namespace Triple
variable {p q : Cmd} {P Q R P' Q' : Assertion} {a b : ℕ} {e : Env}

theorem weaken (h : Triple p P Q a e) (pre : ∀ s, P' s → P s)
    (post : ∀ s, Q s → Q' s) (budget : a ≤ b) : Triple p P' Q' b e := by
  intro s hs
  obtain ⟨hq, ht⟩ := h s (pre s hs)
  exact ⟨post _ hq, ht.trans budget⟩

theorem mono (h : Triple p P Q a e) (ha : a ≤ b) : Triple p P Q b e :=
  h.weaken (fun _ => id) (fun _ => id) ha

theorem skip (P : Assertion) (e : Env := []) : Triple .skip P P 0 e := by
  intro s hs
  exact ⟨hs, le_rfl⟩

theorem seq (h : Triple p P Q a e) (g : Triple q Q R b e) :
    Triple (p ;; q) P R (a + b) e := by
  intro s hs
  obtain ⟨hq, ht⟩ := h s hs
  obtain ⟨hr, hu⟩ := g _ hq
  exact ⟨hr, Nat.add_le_add ht hu⟩

/-- The same execution establishes two postconditions. -/
theorem both (h : Triple p P Q a e) (g : Triple p P R b e) :
    Triple p P (fun s => Q s ∧ R s) (min a b) e := by
  intro s hs
  exact ⟨⟨(h s hs).1, (g s hs).1⟩, le_min (h s hs).2 (g s hs).2⟩

theorem branch (t : Test)
    (yes : Triple p (fun s => P s ∧ t.eval e s = true) Q a e)
    (no : Triple q (fun s => P s ∧ t.eval e s = false) Q b e) :
    Triple (.branch t p q) P Q (t.cost + 1 + max a b) e := by
  intro s hs
  cases h : t.eval e s with
  | false =>
    simpa only [Cmd.run, h, Bool.false_eq_true, if_false, add_le_add_iff_left] using
      no.mono (le_max_right a b) s ⟨hs, h⟩
  | true =>
    simpa only [Cmd.run, h, if_true, add_le_add_iff_left] using
      yes.mono (le_max_left a b) s ⟨hs, h⟩

/-- The count is read once. The invariant need not preserve it. -/
theorem loop (n : Addr) (k : ℕ) (I : ℕ → Assertion) (cost : ℕ → ℕ)
    (init : ∀ s, P s → n.eval e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Triple p (I i) (I (i+1)) (cost i) (i :: e)) :
    Triple (.loop n p) P (I k) (n.cost + 1 + ∑ i ∈ range k, (cost i + 2)) e := by
  intro s hs
  obtain ⟨count, base⟩ := init s hs
  let f := fun i => p.run (i :: e)
  have aux (j : ℕ) (hj : j ≤ k) :
      I j (steps f s j).1 ∧ (steps f s j).2 ≤ ∑ i ∈ range j, (cost i + 2) := by
    induction j with
    | zero => exact ⟨base, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨hi, ht⟩ := ih (by omega)
      obtain ⟨hi', ht'⟩ := step j hj _ hi
      rw [sum_range_succ]
      exact ⟨hi', Nat.add_le_add ht (Nat.add_le_add_right ht' 2)⟩
  simp only [Cmd.run, count, add_le_add_iff_left]
  exact aux k le_rfl

theorem loop_const (n : Addr) (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (init : ∀ s, P s → n.eval e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Triple p (I i) (I (i+1)) c (i :: e)) :
    Triple (.loop n p) P (I k) (n.cost + 1 + k * (c + 2)) e := by
  simpa using loop n k I (fun _ => c) init step

/-- Number of iterations times the cost of one closed subprogram. -/
theorem times (n : Addr) (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (init : ∀ s, P s → n.eval [] s = k ∧ I 0 s)
    (step : ∀ i, i < k → Triple p (I i) (I (i+1)) c) :
    Triple (Cmd.times n p) P (I k) (n.cost + 1 + k * (c + 2)) :=
  loop_const n k I c init (fun i hi => step i hi)

theorem fixed (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (step : ∀ i, i < k → Triple p (I i) (I (i+1)) c) :
    Triple (Cmd.times (.lit k) p) (I 0) (I k) (2 + k * (c + 2)) :=
  times _ k I c (fun _ h => ⟨rfl, h⟩) step

/-- An early exit establishes Q, as does exhausting the bound. -/
theorem early (n : Addr) (t : Test) (k c : ℕ) (I : ℕ → Assertion)
    (init : ∀ s, P s → n.eval e s = k ∧ I 0 s)
    (stop : ∀ i, i < k → ∀ s, I i s → t.eval e s = true → Q s)
    (last : ∀ s, I k s → Q s)
    (step : ∀ i, i < k → Triple p (fun s => I i s ∧ t.eval e s = false) (I (i+1)) c e) :
    Triple (.guardedLoop n t p) P Q (n.cost + 1 + k * (t.cost + 1 + (c + 2))) e := by
  let go := guarded (fun m => t.eval e m) (t.cost + 1) (p.run e)
  have aux (j i : ℕ) (hij : i + j = k) (s : Mem) (hi : I i s) :
      Q (go j s).1 ∧ (go j s).2 ≤ j * (t.cost + 1 + (c + 2)) := by
    induction j generalizing i s with
    | zero =>
      simp only [Nat.add_zero] at hij
      exact ⟨last s (hij ▸ hi), Nat.zero_le _⟩
    | succ j ih =>
      have hik : i < k := by omega
      rw [Nat.succ_mul]
      cases ht : t.eval e s with
      | true =>
        simp only [go, guarded, ht, if_true]
        exact ⟨stop i hik s hi ht, by omega⟩
      | false =>
        obtain ⟨hi', hc⟩ := step i hik s ⟨hi, ht⟩
        obtain ⟨hq, hu⟩ := ih (i+1) (by omega) _ hi'
        simp only [go, guarded, ht, Bool.false_eq_true, if_false]
        unfold go at hu
        exact ⟨hq, by omega⟩
  intro s hs
  obtain ⟨h, hi⟩ := init s hs
  simp only [Cmd.run, h, add_le_add_iff_left]
  exact aux k 0 (by omega) s hi

end Triple

/-- Potential can pay for actual work, including variable iteration costs. -/
theorem amortized (actual charge potential : ℕ → ℕ) (k : ℕ)
    (h : ∀ i, i < k → actual i + potential (i+1) ≤ charge i + potential i) :
    (∑ i ∈ range k, actual i) + potential k ≤ (∑ i ∈ range k, charge i) + potential 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h k (by omega)
    rw [sum_range_succ, sum_range_succ]
    omega

/-- Apply the potential method directly to a loop certificate. -/
theorem Triple.amortized_loop {p : Cmd} {P : Assertion} {e : Env}
    (n : Addr) (k : ℕ) (I : ℕ → Assertion) (cost charge potential : ℕ → ℕ)
    (init : ∀ s, P s → n.eval e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Triple p (I i) (I (i+1)) (cost i) (i :: e))
    (pay : ∀ i, i < k → cost i + potential (i+1) ≤ charge i + potential i) :
    Triple (.loop n p) P (I k)
      (n.cost + 1 + ((∑ i ∈ range k, (charge i + 2)) + potential 0)) e := by
  apply (Triple.loop n k I cost init step).mono
  apply Nat.add_le_add_left
  have h := amortized (fun i => cost i + 2) (fun i => charge i + 2) potential k
    (fun i hi => by have := pay i hi; dsimp; omega)
  exact (Nat.le_add_right _ _).trans h

/-- A comparison principle for arbitrary finite branching, including
unequal subproblem sizes. The recurrence must come from an execution proof. -/
theorem divide_bound (time bound work : ℕ → ℕ) (children : ℕ → Finset ℕ)
    (size : ℕ → ℕ → ℕ) (smaller : ∀ n i, i ∈ children n → size n i < n)
    (recurrence : ∀ n, time n ≤ work n + ∑ i ∈ children n, time (size n i))
    (majorant : ∀ n, work n + ∑ i ∈ children n, bound (size n i) ≤ bound n)
    (n : ℕ) : time n ≤ bound n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact (recurrence n).trans ((Nat.add_le_add_left
      (sum_le_sum fun i hi => ih _ (smaller n i hi)) _).trans (majorant n))

end
end RealRAM
