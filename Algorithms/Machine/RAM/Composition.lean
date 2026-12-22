module

public import Algorithms.Machine.Memory.Frame
public import Algorithms.Machine.RAM.Realization

/-!
# Composition of verified implementations

The first output representation is the second input representation. The intermediate
state is passed directly, and the second budget is evaluated on the intermediate value.
-/

public section

namespace RAMLib.Realizes

open Cslib.GenericRAM

variable {M : Model} {r : ℕ} {α β γ : Type*} {p q : Code M r}
    {A : Rep M r α} {B : Rep M r β} {C : Rep M r γ}
    {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}

/-- Sequence blocks with an explicit proof of how their effects combine. -/
theorem comp {F G H : Data M r → Data M r → Prop}
    (hp : Realizes p A B f T F) (hq : Realizes q B C g U G)
    (frame : ∀ s t u, F s t → G t u → H s u) :
    Realizes (.seq p q) A C (g ∘ f) (fun a => T a + U (f a)) H := by
  intro k a s ha
  obtain ⟨t, step₁, hb, hF⟩ := hp k a s ha
  obtain ⟨u, step₂, hc, hG⟩ := hq k (f a) t hb
  exact ⟨u, step₁.seq step₂, hc, frame s t u hF hG⟩

/-- Sequence framed blocks, collecting both sets of possible changes automatically. -/
theorem compFrame {R S : Set (Fin r)} {W V : Set M.Address}
    (hp : Realizes p A B f T (Frame R W)) (hq : Realizes q B C g U (Frame S V)) :
    Realizes (.seq p q) A C (g ∘ f) (fun a => T a + U (f a)) (Frame (R ∪ S) (W ∪ V)) :=
  hp.comp hq fun _ _ _ h g => h.union g

end RAMLib.Realizes

namespace RAMLib

open Cslib.GenericRAM

variable {M : Model} {r : ℕ} {α β γ : Type*} {p q : Code M r}
    {A : Rep M r α} {B : Rep M r β} {C : Rep M r γ}
    {T : α → ℕ} {U : β → ℕ} {F G H : Data M r → Data M r → Prop}

/-- Only the chosen arm needs to be safe. A failed test cannot select either arm.
The two paths have different control costs in Frontier's assembler. -/
theorem Realizes.branch {c : Cond M r} {f g : α → β} {V : α → ℕ}
    (test : α → Bool) (guard : ∀ k a s, A k a s → c.eval k s = some (test a))
    (yes : Realizes p (fun k a s => A k a s ∧ test a = true) B f T F)
    (no : Realizes q (fun k a s => A k a s ∧ test a = false) B g V F) :
    Realizes (.branch c p q) A B (fun a => if test a then f a else g a)
      (fun a => if test a then T a + 1 else V a + 2) F := by
  intro k a s hs
  cases h : test a with
  | true =>
    obtain ⟨t, run, ht⟩ := yes k a s ⟨hs, h⟩
    simp only [h, ite_true]
    exact ⟨t, run.branch_pos ((guard k a s hs).trans (congrArg some h)), ht⟩
  | false =>
    obtain ⟨t, run, ht⟩ := no k a s ⟨hs, h⟩
    simp only [h, Bool.false_eq_true, ite_false]
    exact ⟨t, run.branch_neg ((guard k a s hs).trans (congrArg some h)), ht⟩

/-- A search implementation chooses one permitted answer per valid input, shared
across all configurations and changes of scratch data. This is the quantifier order
of Frontier's uniform search, strengthened to allow calls on intermediate states. -/
@[expose] def Solves (p : Code M r) (A : Rep M r α) (B : Rep M r β)
    (valid : α → Prop) (R : α → β → Prop) (T : α → ℕ)
    (F : Data M r → Data M r → Prop) : Prop :=
  ∀ a, valid a → ∃ b, R a b ∧ ∀ k s, A k a s →
    ∃ t, ExecWithin k p s t (T a) ∧ B k b t ∧ F s t

variable {valid : α → Prop} {R : α → β → Prop}

/-- Forget how the implementation chooses between valid answers. -/
theorem Realizes.solves {f : α → β} (h : Realizes p A B f T F)
    (spec : ∀ a, valid a → R a (f a)) : Solves p A B valid R T F :=
  fun a ha => ⟨_, spec a ha, fun k => h k a⟩

/-- The second program must accept every permitted intermediate answer.
The total budget may depend on the original input alone. -/
theorem Solves.comp {ready : β → Prop} {S : β → γ → Prop} {V : α → ℕ}
    (hp : Solves p A B valid R T F) (hq : Solves q B C ready S U G)
    (pre : ∀ a b, valid a → R a b → ready b)
    (time : ∀ a b, valid a → R a b → T a + U b ≤ V a)
    (frame : ∀ s t u, F s t → G t u → H s u) :
    Solves (.seq p q) A C valid (fun a c => ∃ b, R a b ∧ S b c) V H := by
  intro a ha
  obtain ⟨b, hab, left⟩ := hp a ha
  obtain ⟨c, hbc, right⟩ := hq b (pre a b ha hab)
  refine ⟨c, ⟨b, hab, hbc⟩, ?_⟩
  intro k s hs
  obtain ⟨t, step₁, ht, hf⟩ := left k s hs
  obtain ⟨u, step₂, hu, hg⟩ := right k t ht
  exact ⟨u, (step₁.seq step₂).mono (time a b ha hab), hu, frame s t u hf hg⟩

end RAMLib

namespace RAMLib.Realizes
open Cslib.GenericRAM

/-- Evaluate two functions of a shared input once each. The caller proves that
the first call leaves the input available and the second leaves both results. -/
theorem pair {M : Model} {r : ℕ} {α β γ : Type*} {p q : Code M r}
    {A : Rep M r α} {B : Rep M r β} {C : Rep M r γ}
    {f : α → β} {g : α → γ} {T U : α → ℕ}
    {R S : Set (Fin r)} {W V : Set M.Address}
    (hp : Realizes p A B f T (Frame R W)) (hq : Realizes q A C g U (Frame S V))
    (out : Rep M r (β × γ))
    (keep : ∀ k a s t, A k a s → Frame R W s t → A k a t)
    (join : ∀ k b c t u, B k b t → C k c u → Frame S V t u → out k (b,c) u) :
    Realizes (.seq p q) A out (fun a => (f a, g a)) (fun a => T a + U a)
      (Frame (R ∪ S) (W ∪ V)) := by
  intro k a s hs
  obtain ⟨t, left, ht, hst⟩ := hp k a s hs
  obtain ⟨u, right, hu, htu⟩ := hq k a t (keep k a s t hs hst)
  exact ⟨u, left.seq right, join k _ _ t u ht hu htu, hst.union htu⟩

end RAMLib.Realizes
