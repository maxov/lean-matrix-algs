import RealRAM.Kernels

namespace RealRAM
noncomputable section

/-- A vector with its runtime dimension. -/
structure Packed where
  n : ℕ
  x : Vec n

def vectorRep (a : Bank) : Rep Packed := fun v s => s.nat 0 0 = v.n ∧ Holds a v.x s

theorem vector_unique (a : Bank) : Unambiguous (vectorRep a) := by
  rintro ⟨n, x⟩ ⟨k, y⟩ s ⟨hn, hx⟩ ⟨hk, hy⟩
  change s.nat 0 0 = n at hn
  change s.nat 0 0 = k at hk
  have h := hn.symm.trans hk
  cases h
  have hxy : x = y := Holds.unique x y s hx hy
  subst y
  rfl

def pad {α : Type} [Zero α] {n : ℕ} (x : Fin n → α) (i : ℕ) : α :=
  if h : i < n then x ⟨i,h⟩ else 0

@[simp] theorem pad_val {α : Type} [Zero α] {n : ℕ} (x : Fin n → α) (i : Fin n) :
    pad x i.val = x i := by simp [pad]

end
end RealRAM
