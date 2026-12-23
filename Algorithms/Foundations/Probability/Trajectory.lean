module

public import Algorithms.Foundations.Probability.Risk

/-! Composing local execution certificates along a supplied random tape.
Each certificate can give an exact cost by a relation, even when it is
inconvenient to calculate that cost separately from constructing a run. -/
@[expose] public section
namespace SC

theorem playCost_scale {S Ω : Type} {a c : S → Ω → ℕ} {r : ℕ}
    (h : ∀ s x, a s x ≤ r * c s x) (step : S → Ω → S) (n : ℕ) (s : S) (t : Fin n → Ω) :
    playCost step a n s t ≤ r * playCost step c n s t := by
  induction n generalizing s with
  | zero => simp [playCost]
  | succ n ih =>
    rw [playCost,playCost,Nat.mul_add]
    exact Nat.add_le_add (h _ _) (ih _ _)

variable {S Ω : Type} (step : S → Ω → S) (run : S → Ω → ℕ → Prop)

def Charged : (n : ℕ) → S → (Fin n → Ω) → ℕ → Prop
  | 0,_,_,a => a = 0
  | n+1,s,t,a =>
    ∃ u v, run s (t 0) u ∧ Charged n (step s (t 0)) (Fin.tail t) v ∧ a = u+v

variable {step run} {check : S → Ω → Prop} {I : ℕ → S → Prop}
  {s : S} {n i : ℕ} {t : Fin n → Ω}

/-- Recover each check along a separately defined state sequence. -/
theorem During.along (ok : During step check n s t) (state : ℕ → S) (init : state 0 = s)
    (advance : ∀ j (h : j < n), state (j+1) = step (state j) (t ⟨j,h⟩)) :
    ∀ j (h : j < n), check (state j) (t ⟨j,h⟩) := by
  induction n generalizing s state with
  | zero => exact fun j h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro j h
    cases j with
    | zero => rw [init]; exact ok.1
    | succ j =>
      exact ih ok.2 (fun i => state (i+1)) (by rw [advance 0 (by omega),init]; rfl)
        (fun i hi => advance (i+1) (by omega)) j (by omega)

theorem play_along (state : ℕ → S) (init : state 0 = s)
    (advance : ∀ j (h : j < n), state (j+1) = step (state j) (t ⟨j,h⟩)) :
    play step n s t = state n := by
  induction n generalizing s state with
  | zero => exact init.symm
  | succ n ih =>
    rw [play,← init]
    exact ih (fun i => state (i+1)) (advance 0 (by omega)) (fun i hi => advance (i+1) (by omega))

theorem during_of_along (state : ℕ → S) (init : state 0 = s)
    (advance : ∀ j (h : j < n), state (j+1) = step (state j) (t ⟨j,h⟩))
    (ok : ∀ j (h : j < n), check (state j) (t ⟨j,h⟩)) : During step check n s t := by
  induction n generalizing s state with
  | zero => trivial
  | succ n ih =>
    rw [← init]
    exact ⟨ok 0 (by omega),ih (fun i => state (i+1)) (advance 0 (by omega))
      (fun i hi => advance (i+1) (by omega)) (fun i hi => ok (i+1) (by omega))⟩

theorem During.mono {next : S → Ω → Prop}
    (ok : During step check n s t) (imp : ∀ s a, check s a → next s a) :
    During step next n s t := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact ⟨imp _ _ ok.1,ih ok.2⟩

/-- Strengthen the observations on a tape by carrying an indexed
invariant. A step sees its position and the invariant at its own prefix. -/
theorem During.withInvariant {next : S → Ω → Prop}
    (ok : During step check n s t) (start : I i s)
    (imp : ∀ j, j < i+n → ∀ s, I j s → ∀ a, check s a →
      next s a ∧ I (j+1) (step s a)) : During step next n s t := by
  induction n generalizing s i with
  | zero => trivial
  | succ n ih =>
    obtain ⟨head,h⟩ := imp i (by omega) s start (t 0) ok.1
    exact ⟨head,ih ok.2 h (fun j hj => imp j (by omega))⟩

/-- Compose execution proofs checked on just the visited prefixes.
The account can record any cumulative budget in the state. -/
theorem charged_of_during (account : S → ℕ)
    (next : ∀ j, j < i+n → ∀ s, I j s → ∀ a, check s a → I (j+1) (step s a) ∧
      ∃ u, run s a u ∧ account s + u ≤ account (step s a))
    (start : I i s) (ok : During step check n s t) :
    ∃ cost, Charged step run n s t cost ∧ account s + cost ≤ account (play step n s t) := by
  induction n generalizing s i with
  | zero => exact ⟨0,rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨inv,u,head,le⟩ := next i (by omega) s start (t 0) ok.1
    obtain ⟨v,tail,bound⟩ := ih (fun j hj => next j (by omega)) inv ok.2
    refine ⟨u+v,⟨u,v,head,tail,rfl⟩,?_⟩
    rw [play,← Nat.add_assoc]
    exact (Nat.add_le_add_right le _).trans bound

/-- Accumulate measured runs on a tape when the per-step bound holds on reachable states. -/
theorem charged_le {limit : ℕ}
    (next : ∀ j s, I j s → ∀ a, I (j+1) (step s a) ∧ ∃ u, run s a u ∧ u ≤ limit)
    (start : I i s) (t : Fin n → Ω) :
    ∃ cost, Charged step run n s t cost ∧ cost ≤ n*limit := by
  induction n generalizing s i with
  | zero => exact ⟨0,rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨inv,u,head,le⟩ := next i s start (t 0)
    obtain ⟨v,tail,bound⟩ := ih inv (Fin.tail t)
    exact ⟨u+v,⟨u,v,head,tail,rfl⟩,by rw [Nat.succ_mul,add_comm]; exact Nat.add_le_add bound le⟩

end SC
