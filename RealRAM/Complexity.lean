import RealRAM.Rules
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Log

namespace RealRAM
open Filter Asymptotics
noncomputable section

abbrev Rep (α : Type) := α → Assertion

variable {α β γ : Type}

def Rep.pair (A : Rep α) (B : Rep β) : Rep (α × β) :=
  fun x s => A x.1 s ∧ B x.2 s

def Unambiguous (A : Rep α) : Prop := ∀ x y s, A x s → A y s → x = y

/-- Witness-level interface. A relation may depend on the input, and
the postcondition is checked on the actual final machine state. -/
def Solves (p : Cmd) (A : Rep α) (B : Rep β) (pre : α → Prop)
    (spec : α → β → Prop) (T : α → ℕ) : Prop :=
  ∀ x, pre x → Triple p (A x) (fun s => ∃ y, spec x y ∧ B y s) (T x)

def Computes (p : Cmd) (A : Rep α) (B : Rep β) (f : α → β) (T : α → ℕ) : Prop :=
  ∀ x, Triple p (A x) (B (f x)) (T x)

/-- A single finite program, independent of x. Admissible inputs must
be representable, and a physical output must determine a unique value. -/
def SolvableInTime (A : Rep α) (B : Rep β) (pre : α → Prop)
    (spec : α → β → Prop) (T : α → ℕ) : Prop :=
  (∀ x, pre x → ∃ s, A x s) ∧ Unambiguous B ∧ ∃ p, Solves p A B pre spec T

def ComputableInTime (A : Rep α) (B : Rep β) (f : α → β) (T : α → ℕ) : Prop :=
  SolvableInTime A B (fun _ => True) (fun x y => y = f x) T

variable {A : Rep α} {B : Rep β} {C : Rep γ} {p q : Cmd}
  {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}

theorem computable_iff : ComputableInTime A B f T ↔
    (∀ x, ∃ s, A x s) ∧ Unambiguous B ∧ ∃ p, Computes p A B f T := by
  simp [ComputableInTime, SolvableInTime, Solves, Computes, Triple]

theorem Computes.comp (hg : Computes q B C g U) (hf : Computes p A B f T) :
    Computes (p ;; q) A C (g ∘ f) (fun x => T x + U (f x)) :=
  fun x => (hf x).seq (hg (f x))

theorem ComputableInTime.comp (hg : ComputableInTime B C g U) (hf : ComputableInTime A B f T) :
    ComputableInTime A C (g ∘ f) (fun x => T x + U (f x)) := by
  obtain ⟨_, u, q, hq⟩ := computable_iff.mp hg
  obtain ⟨t, _, p, hp⟩ := computable_iff.mp hf
  exact computable_iff.mpr ⟨t, u, _, hq.comp hp⟩

/-- Pass an intermediate by reference. The first program must preserve A. -/
theorem Computes.letBind (hf : Computes p A (Rep.pair A B) (fun x => (x, f x)) T)
    {g : α × β → γ} {V : α × β → ℕ} (hg : Computes q (Rep.pair A B) C g V) :
    Computes (p ;; q) A C (fun x => g (x, f x)) (fun x => T x + V (x, f x)) :=
  hg.comp hf

theorem Computes.fst (A : Rep α) (B : Rep β) :
    Computes .skip (Rep.pair A B) A Prod.fst (fun _ => 0) :=
  fun _ _ h => ⟨h.1, le_rfl⟩

theorem Computes.snd (A : Rep α) (B : Rep β) :
    Computes .skip (Rep.pair A B) B Prod.snd (fun _ => 0) :=
  fun _ _ h => ⟨h.2, le_rfl⟩

/-- Pairing requires a preservation proof for the second computation. -/
theorem Computes.pair (hf : Computes p A (Rep.pair A B) (fun x => (x, f x)) T)
    {h : α → γ} {V : α → ℕ}
    (hq : ∀ x, Triple q (fun s => A x s ∧ B (f x) s)
      (fun s => B (f x) s ∧ C (h x) s) (V x)) :
    Computes (p ;; q) A (Rep.pair B C) (fun x => (f x, h x)) (fun x => T x + V x) :=
  fun x => (hf x).seq (hq x)

/-- A bound on all inputs, with its growth measured along a chosen filter. -/
def ComputableInO (A : Rep α) (B : Rep β) (f : α → β) (L : Filter α) (G : α → ℕ) : Prop :=
  ∃ T, ComputableInTime A B f T ∧ (fun x => (T x : ℝ)) =O[L] (fun x => (G x : ℝ))

def ComputableInSoftO (A : Rep α) (B : Rep β) (f : α → β) (L : Filter α)
    (G size : α → ℕ) : Prop :=
  ∃ d : ℕ, ComputableInO A B f L (fun x => G x * (1 + Nat.log 2 (size x + 1)) ^ d)

theorem bigO_of_le {G : α → ℕ} (L : Filter α) (c : ℕ)
    (h : ∀ x, T x ≤ c * G x) :
    (fun x => (T x : ℝ)) =O[L] (fun x => (G x : ℝ)) := by
  apply IsBigO.of_bound (c : ℝ)
  filter_upwards with x
  simp only [Real.norm_natCast]
  exact_mod_cast h x

theorem ComputableInTime.bigO (h : ComputableInTime A B f T) (L : Filter α)
    (G : α → ℕ) (c : ℕ) (bound : ∀ x, T x ≤ c * G x) : ComputableInO A B f L G :=
  ⟨T, h, bigO_of_le L c bound⟩

end
end RealRAM

namespace RealRAM
noncomputable section

/-- Iterate a represented endomorphism a data-dependent number of times.
Only the entry state has to store the count. The cost envelope may depend
on that same input, even if the actual intermediate cost varies. -/
theorem ComputableInTime.iterate {α : Type} {A : Rep α} {f : α → α} {T : α → ℕ}
    (h : ComputableInTime A A f T) (count : Addr) (k c : α → ℕ)
    (read : ∀ x s, A x s → count.eval [] s = k x)
    (bound : ∀ x i, i < k x → T (f^[i] x) ≤ c x) :
    ComputableInTime A A (fun x => f^[k x] x)
      (fun x => count.cost + 1 + k x * (c x + 2)) := by
  obtain ⟨total, unique, p, hp⟩ := computable_iff.mp h
  refine computable_iff.mpr ⟨total, unique, Cmd.times count p, ?_⟩
  intro x
  apply Triple.times count (k x) (fun i => A (f^[i] x)) (c x)
    (fun s hs => ⟨read x s hs, hs⟩)
  intro i hi
  rw [Function.iterate_succ_apply']
  exact (hp _).mono (bound x i hi)

theorem ComputableInTime.fixed {α : Type} {A : Rep α} {f : α → α} {c : ℕ}
    (h : ComputableInTime A A f (fun _ => c)) (k : ℕ) :
    ComputableInTime A A (f^[k]) (fun _ => 2 + k * (c + 2)) :=
  h.iterate (.lit k) (fun _ => k) (fun _ => c) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

end
end RealRAM

namespace RealRAM
noncomputable section

variable {α β : Type} {A : Rep α} {B : Rep β} {f g : α → β} {T U : α → ℕ}

/-- Only a machine test may select the runtime branch. -/
theorem ComputableInTime.branch (yes : ComputableInTime A B f T)
    (no : ComputableInTime A B g U) (test : Test) (cond : α → Bool)
    (guard : ∀ x s, A x s → test.eval [] s = cond x) :
    ComputableInTime A B (fun x => if cond x then f x else g x)
      (fun x => test.cost + 1 + if cond x then T x else U x) := by
  obtain ⟨tot, uniq, p, hp⟩ := computable_iff.mp yes
  obtain ⟨_, _, q, hq⟩ := computable_iff.mp no
  refine computable_iff.mpr ⟨tot, uniq, .branch test p q, ?_⟩
  intro x s hs
  cases h : cond x with
  | true => simpa only [Cmd.run, guard x s hs, h, if_true, add_le_add_iff_left] using hp x s hs
  | false => simpa only [Cmd.run, guard x s hs, h, Bool.false_eq_true, if_false,
      add_le_add_iff_left] using hq x s hs

theorem ComputableInO.soft {L : Filter α} (h : ComputableInO A B f L T) (size : α → ℕ) :
    ComputableInSoftO A B f L T size := by
  exact ⟨0, by simpa using h⟩

end
end RealRAM
