import Algorithms.Machine.Compilation.Compiler.Control

/-! Read off the transitions of a placed fragment inside a larger
machine. These facts do not require a disjointness hypothesis. -/
namespace BitComplexity.Wire
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q} {p q : Fragment}

def Linked (t : Q → Row Q) (p : Fragment) (i j : Q) : Prop :=
  ∃ l : p.Labels → Q, i = (p.place l j).1 ∧ ∀ a, t (l a) = (p.place l j).2 a

namespace Linked

theorem empty (h : Linked t .empty i j) : i = j :=
  let ⟨_,e,_⟩ := h; e

theorem single {f : {Q : Type} → Q → Q → Row Q}
    (h : Linked t (.single f) i j) : t i = f i j := by
  obtain ⟨l,rfl,a⟩ := h
  exact a ()

theorem seq (h : Linked t (.seq p q) i k) :
    ∃ j, Linked t p i j ∧ Linked t q j k := by
  obtain ⟨l,rfl,a⟩ := h
  exact ⟨(q.place (l ∘ Sum.inr) k).1,
    ⟨l ∘ Sum.inl,rfl,fun b => a (.inl b)⟩,⟨l ∘ Sum.inr,rfl,fun b => a (.inr b)⟩⟩

theorem branch (h : Linked t (.branch p q) i k) :
    ∃ x y, t i = send .discard x y ∧ Linked t p x k ∧ Linked t q y k := by
  obtain ⟨l,rfl,a⟩ := h
  exact ⟨_,_,a none,⟨fun j => l (some (.inl j)),rfl,fun b => a (some (.inl b))⟩,
    ⟨fun j => l (some (.inr j)),rfl,fun b => a (some (.inr b))⟩⟩

theorem loop {m : Route} (h : Linked t (.loop m p) i k) :
    ∃ j, t i = send m j k ∧ Linked t p j i := by
  obtain ⟨l,rfl,a⟩ := h
  exact ⟨_,a none,⟨l ∘ some,rfl,fun b => a (some b)⟩⟩
end Linked

end
end BitComplexity.Wire
