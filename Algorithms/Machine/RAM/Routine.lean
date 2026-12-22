module

public import Algorithms.Machine.RAM.Composition

/-! A certified call with mathematical endpoints. Linking retains both
effects, including the intermediate witness. The price depends on the actual
argument. No new instruction semantics are needed. -/
@[expose] public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r : ℕ} {α β γ : Type*}

structure Routine (A : Rep M r α) (B : Rep M r β) (f : α → β) where
  code : Code M r
  cost : α → ℕ
  effect : Data M r → Data M r → Prop
  call : Realizes code A B f cost effect

variable {A : Rep M r α} {B B' : Rep M r β} {C : Rep M r γ}
  {f : α → β} {g : β → γ}

def Realizes.routine {p : Code M r} {T : α → ℕ} {F : Data M r → Data M r → Prop}
    (h : Realizes p A B f T F) : Routine A B f :=
  ⟨p,T,F,h⟩

namespace Routine

def andThen (p : Routine A B f) (q : Routine B C g) : Routine A C (g ∘ f) where
  code := .seq p.code q.code
  cost x := p.cost x + q.cost (f x)
  effect s u := ∃ t, p.effect s t ∧ q.effect t u
  call := p.call.comp q.call fun _ t _ hp hq => ⟨t,hp,hq⟩

/-- A change of representation implements the identity. The adapter may
copy data or merely change the proof in the zero-instruction case. -/
def via (p : Routine A B f) (adapter : Routine B B' id) (q : Routine B' C g) :
    Routine A C (g ∘ f) := (p.andThen adapter).andThen q

def view (h : ∀ w y s, B w y s → B' w y s) : Routine B B' id where
  code := .skip
  cost _ := 0
  effect := Eq
  call := fun w y s hy => ⟨s,Cslib.Program.ExecWithin.skip,h w y s hy,rfl⟩

@[simp] theorem andThen_cost (p : Routine A B f) (q : Routine B C g) (x : α) :
    (p.andThen q).cost x = p.cost x + q.cost (f x) := rfl

@[simp] theorem via_cost (p : Routine A B f) (adapter : Routine B B' id)
    (q : Routine B' C g) (x : α) :
    (p.via adapter q).cost x = p.cost x + adapter.cost (f x) + q.cost (f x) := rfl

/-- A size estimate for the intermediate is needed only if replacing the
two prices by bounds in terms of the original input size. -/
theorem via_bound (p : Routine A B f) (adapter : Routine B B' id) (q : Routine B' C g)
    {size : α → ℕ} {mid : β → ℕ} {T U V L : ℕ → ℕ}
    (left : ∀ x, p.cost x ≤ T (size x)) (extent : ∀ x, mid (f x) ≤ L (size x))
    (convert : ∀ y, adapter.cost y ≤ U (mid y)) (right : ∀ y, q.cost y ≤ V (mid y))
    (mu : Monotone U) (mv : Monotone V) (x : α) :
    (p.via adapter q).cost x ≤ T (size x) + U (L (size x)) + V (L (size x)) :=
  Nat.add_le_add (Nat.add_le_add (left x) ((convert _).trans (mu (extent x))))
    ((right _).trans (mv (extent x)))

end Routine
end RAMLib
