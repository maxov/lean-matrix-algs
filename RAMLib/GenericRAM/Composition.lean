module

public import RAMLib.GenericRAM.Frame
public import RAMLib.GenericRAM.Realization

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
