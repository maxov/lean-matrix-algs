import RealRAM.Machine
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace RealRAM
noncomputable section
open Finset

abbrev Assertion := Memory → Prop
abbrev Post := Memory → Memory → Prop

variable {d : ℕ} {ext : Bool}

def Triple (p : Code ext d) (e : Env d) (P : Assertion) (Q : Post) (T : ℕ) : Prop :=
  ∀ s, P s → Q s (run p e s).value ∧ (run p e s).usage.steps ≤ T

namespace Triple
variable {p q : Code ext d} {e : Env d} {P P' : Assertion} {Q R : Post} {a b : ℕ}

theorem consequence (h : Triple p e P Q a) (pre : ∀ s, P' s → P s)
    (post : ∀ s t, P' s → Q s t → R s t) (time : a ≤ b) : Triple p e P' R b :=
  fun s hs => let ⟨out, cost⟩ := h s (pre s hs)
              ⟨post _ _ hs out, cost.trans time⟩

theorem skip (P : Assertion) (e : Env d) :
    Triple (Code.skip (ext := ext)) e P (· = ·) 0 := fun _ _ => ⟨rfl, le_rfl⟩

theorem store (P : Assertion) (e : Env d) (b : ℕ) (i : NatExpr d ext) (x : ScalarExpr d ext) :
    Triple (.store b i x) e P (fun s t => t = s.write b (i.read e s) (x.read e s))
      (i.cost + x.cost + 1) := fun _ _ => ⟨rfl, le_rfl⟩

theorem storeNat (P : Assertion) (e : Env d) (b : ℕ) (i x : NatExpr d ext) :
    Triple (.storeNat b i x) e P (fun s t => t = s.writeNat b (i.read e s) (x.read e s))
      (i.cost + x.cost + 1) := fun _ _ => ⟨rfl, le_rfl⟩

theorem seq (h : Triple p e P Q a)
    (g : ∀ s, P s → Triple q e (Q s) (fun _ t => R s t) b) :
    Triple (p ;; q) e P R (a+b) := by
  intro s hs
  obtain ⟨mid, t⟩ := h s hs
  obtain ⟨out, u⟩ := g s hs _ mid
  exact ⟨out, Nat.add_le_add t u⟩

theorem branch (test : Test d ext)
    (yes : Triple p e (fun s => P s ∧ test.read e s = true) Q a)
    (no : Triple q e (fun s => P s ∧ test.read e s = false) Q b) :
    Triple (.branch test p q) e P Q (test.cost + 1 + max a b) := by
  intro s hs
  cases h : test.read e s
  · obtain ⟨hq, ht⟩ := no s ⟨hs,h⟩
    simp only [run, Test.eval, h, Bool.false_eq_true, if_false, Usage.append, add_le_add_iff_left]
    exact ⟨hq, ht.trans (le_max_right ..)⟩
  · obtain ⟨hq, ht⟩ := yes s ⟨hs,h⟩
    simp only [run, Test.eval, h, if_true, Usage.append, add_le_add_iff_left]
    exact ⟨hq, ht.trans (le_max_left ..)⟩

theorem loop {body : Code ext (d+1)} (n : NatExpr d ext) (k : ℕ) (I : ℕ → Post) (c : ℕ → ℕ)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s s)
    (step : ∀ i, i < k → ∀ s, P s →
      Triple body (push i e) (I i s) (fun _ => I (i+1) s) (c i)) :
    Triple (.forRange n body) e P (I k) (n.cost + 1 + ∑ i ∈ range k, (c i + 2)) := by
  intro s hs
  obtain ⟨count, base⟩ := init s hs
  let f := fun i => body.run (push i e)
  have aux (j : ℕ) (hj : j ≤ k) :
      I j s (iterations f s j).value ∧
      (iterations f s j).usage.steps ≤ ∑ i ∈ range j, (c i + 2) := by
    induction j with
    | zero => exact ⟨base, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨hi, ht⟩ := ih (by omega)
      obtain ⟨hi', ht'⟩ := step j hj s hs _ hi
      rw [sum_range_succ]
      exact ⟨hi', Nat.add_le_add ht (Nat.add_le_add_right ht' 2)⟩
  simp only [run, NatExpr.eval, count, Usage.append, add_le_add_iff_left]
  exact aux k le_rfl

theorem loop_const {body : Code ext (d+1)} (n : NatExpr d ext) (k : ℕ) (I : ℕ → Post) (c : ℕ)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s s)
    (step : ∀ i, i < k → ∀ s, P s →
      Triple body (push i e) (I i s) (fun _ => I (i+1) s) c) :
    Triple (.forRange n body) e P (I k) (n.cost + 1 + k * (c + 2)) := by
  simpa using loop n k I (fun _ => c) init step

/-- Track a natural-value bound along the very same invariant and execution. -/
theorem loop_peak {body : Code ext (d+1)} (n : NatExpr d ext) (k m : ℕ) (I : ℕ → Post)
    (init : ∀ s, P s → n.read e s = k ∧ n.peak e s ≤ m ∧ I 0 s s)
    (step : ∀ i, i < k → ∀ s, P s → ∀ t, I i s t →
      let r := run body (push i e) t
      I (i+1) s r.value ∧ r.usage.peakNat ≤ m) :
    ∀ s, P s → (run (.forRange n body) e s).usage.peakNat ≤ m := by
  intro s hs
  obtain ⟨hk, hm, h₀⟩ := init s hs
  have bound := (n.le_peak e s).trans hm
  rw [hk] at bound
  let f := fun i => body.run (push i e)
  have aux (j : ℕ) (hj : j ≤ k) :
      I j s (iterations f s j).value ∧ (iterations f s j).usage.peakNat ≤ m := by
    induction j with
    | zero => exact ⟨h₀, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨hi, h⟩ := ih (by omega)
      obtain ⟨hi', h'⟩ := step j hj s hs _ hi
      exact ⟨hi', max_le h (max_le h' (hj.trans bound))⟩
  simp only [run, NatExpr.eval, Usage.append, hk]
  exact max_le (max_le hm (Nat.zero_le _)) (aux k le_rfl).2

theorem withPeak (h : Triple p e P Q a) (m : ℕ)
    (peak : ∀ s, P s → (run p e s).usage.peakNat ≤ m) (s : Memory) (hs : P s) :
    let r := run p e s
    Q s r.value ∧ r.usage.steps ≤ a ∧ r.usage.peakNat ≤ m :=
  ⟨(h s hs).1, (h s hs).2, peak s hs⟩
end Triple

/-- Unary specialization used by kernels whose precondition already fixes
the entry state. The instruction set is inferred from the code. -/
def Hoare (p : Code ext d) (P Q : Assertion) (T : ℕ) (e : Env d := by exact RealRAM.emptyEnv) : Prop :=
  Triple p e P (fun _ => Q) T

namespace Hoare
variable {p q : Code ext d} {P Q R P' Q' : Assertion} {a b : ℕ} {e : Env d}

theorem weaken (h : Hoare p P Q a e) (pre : ∀ s, P' s → P s)
    (post : ∀ s, Q s → Q' s) (budget : a ≤ b) : Hoare p P' Q' b e := by
  intro s hs
  obtain ⟨hq, ht⟩ := h s (pre s hs)
  exact ⟨post _ hq, ht.trans budget⟩

theorem mono (h : Hoare p P Q a e) (ha : a ≤ b) : Hoare p P Q b e :=
  h.weaken (fun _ => id) (fun _ => id) ha

theorem skip (P : Assertion) (e : Env d := by exact RealRAM.emptyEnv) : Hoare (ext := ext) .skip P P 0 e := by
  intro s hs
  exact ⟨hs, le_rfl⟩

theorem seq (h : Hoare p P Q a e) (g : Hoare q Q R b e) :
    Hoare (p ;; q) P R (a + b) e := by
  intro s hs
  obtain ⟨hq, ht⟩ := h s hs
  obtain ⟨hr, hu⟩ := g _ hq
  exact ⟨hr, Nat.add_le_add ht hu⟩

/-- The same execution establishes two postconditions. -/
theorem both (h : Hoare p P Q a e) (g : Hoare p P R b e) :
    Hoare p P (fun s => Q s ∧ R s) (min a b) e := by
  intro s hs
  exact ⟨⟨(h s hs).1, (g s hs).1⟩, le_min (h s hs).2 (g s hs).2⟩

theorem branch (t : Test d ext)
    (yes : Hoare p (fun s => P s ∧ t.read e s = true) Q a e)
    (no : Hoare q (fun s => P s ∧ t.read e s = false) Q b e) :
    Hoare (.branch t p q) P Q (t.cost + 1 + max a b) e :=
  Triple.branch (Q := fun _ => Q) t yes no

/-- The count is read once. The invariant need not preserve it. -/
theorem loop {p : Code ext (d+1)} (n : NatExpr d ext) (k : ℕ) (I : ℕ → Assertion) (cost : ℕ → ℕ)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Hoare p (I i) (I (i+1)) (cost i) (push i e)) :
    Hoare (.forRange n p) P (I k) (n.cost + 1 + ∑ i ∈ range k, (cost i + 2)) e :=
  Triple.loop n k (fun i _ => I i) cost init (fun i hi _ _ => step i hi)

theorem loop_const {p : Code ext (d+1)} (n : NatExpr d ext) (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Hoare p (I i) (I (i+1)) c (push i e)) :
    Hoare (.forRange n p) P (I k) (n.cost + 1 + k * (c + 2)) e := by
  simpa using loop n k I (fun _ => c) init step

/-- Number of iterations times the cost of one closed subprogram. -/
theorem times {p : Code ext 0} (n : NatExpr 0 ext) (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (init : ∀ s, P s → n.read emptyEnv s = k ∧ I 0 s)
    (step : ∀ i, i < k → Hoare p (I i) (I (i+1)) c) :
    Hoare (Code.times n p) P (I k) (n.cost + 1 + k * (c + 2)) :=
  loop_const n k I c init (fun i hi => step i hi)

theorem fixed {p : Code ext 0} (k : ℕ) (I : ℕ → Assertion) (c : ℕ)
    (step : ∀ i, i < k → Hoare p (I i) (I (i+1)) c) :
    Hoare (Code.times (.lit k) p) (I 0) (I k) (2 + k * (c + 2)) :=
  times _ k I c (fun _ h => ⟨rfl, h⟩) step

/-- An early exit establishes Q, as does exhausting the bound. -/
theorem early (n : NatExpr d ext) (t : Test d ext) (k c : ℕ) (I : ℕ → Assertion)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s)
    (stop : ∀ i, i < k → ∀ s, I i s → t.read e s = true → Q s)
    (last : ∀ s, I k s → Q s)
    (step : ∀ i, i < k → Hoare p (fun s => I i s ∧ t.read e s = false) (I (i+1)) c e) :
    Hoare (.guardedLoop n t p) P Q (n.cost + 1 + k * (t.cost + 1 + (c + 2))) e := by
  let go := guarded (t.eval e) (p.run e)
  have aux (j i : ℕ) (hij : i + j = k) (s : Memory) (hi : I i s) :
      Q (go j s).1 ∧ (go j s).usage.steps ≤ j * (t.cost + 1 + (c + 2)) := by
    induction j generalizing i s with
    | zero =>
      simp only [Nat.add_zero] at hij
      exact ⟨last s (hij ▸ hi), Nat.zero_le _⟩
    | succ j ih =>
      have hik : i < k := by omega
      rw [Nat.succ_mul]
      cases ht : t.read e s with
      | true =>
        simp only [go, guarded, Test.eval, Usage.append, ht, if_true]
        exact ⟨stop i hik s hi ht, by omega⟩
      | false =>
        obtain ⟨hi', hc⟩ := step i hik s ⟨hi, ht⟩
        obtain ⟨hq, hu⟩ := ih (i+1) (by omega) _ hi'
        simp only [go, guarded, Test.eval, Usage.append, ht, Bool.false_eq_true, if_false]
        unfold go Test.eval at hu
        exact ⟨hq, by omega⟩
  intro s hs
  obtain ⟨h, hi⟩ := init s hs
  simp only [Code.run, NatExpr.eval, Usage.append, h, add_le_add_iff_left]
  exact aux k 0 (by omega) s hi

end Hoare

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
theorem Hoare.amortized_loop {p : Code ext (d+1)} {P : Assertion} {e : Env d}
    (n : NatExpr d ext) (k : ℕ) (I : ℕ → Assertion) (cost charge potential : ℕ → ℕ)
    (init : ∀ s, P s → n.read e s = k ∧ I 0 s)
    (step : ∀ i, i < k → Hoare p (I i) (I (i+1)) (cost i) (push i e))
    (pay : ∀ i, i < k → cost i + potential (i+1) ≤ charge i + potential i) :
    Hoare (.forRange n p) P (I k)
      (n.cost + 1 + ((∑ i ∈ range k, (charge i + 2)) + potential 0)) e := by
  apply (Hoare.loop n k I cost init step).mono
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
