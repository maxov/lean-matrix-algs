import RealRAM.Kernels

namespace RealRAM
noncomputable section

/-- A vector with its runtime dimension. -/
structure Packed where
  n : ℕ
  x : Vec n

def vectorRep (a : BankId) : Rep Packed := fun v s => s.nat 0 0 = v.n ∧ Holds a v.x s

theorem vector_unique (a : BankId) : Unambiguous (vectorRep a) := by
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

def vectorLayout (b : ℕ) : Layout Packed :=
  ⟨vectorRep b, fun v => ⟨⟨fun _ _ => v.n, fun _ => pad v.x⟩, rfl, pad_val v.x⟩,
    vector_unique b⟩

def scalarLayout (b : ℕ) : Layout ℝ where
  holds x s := s.scalar b 0 = x
  total x := ⟨⟨fun _ _ => 0, fun _ _ => x⟩, rfl⟩
  unique _ _ _ h k := h.symm.trans k

export MatrixAlgorithms.Vector (PairInput)
namespace PairInput
export MatrixAlgorithms.Vector.PairInput (mk n x y)
end PairInput

def pairLayout (a b : ℕ) (ne : a ≠ b) : Layout PairInput where
  holds v s := s.nat 0 0 = v.n ∧ Holds a v.x s ∧ Holds b v.y s
  total v := by
    refine ⟨⟨fun _ _ => v.n, fun i => if i = a then pad v.x else pad v.y⟩,
      rfl, fun i => ?_, fun i => ?_⟩ <;> simp [ne.symm]
  unique := by
    rintro ⟨n,x,y⟩ ⟨m,u,v⟩ s ⟨hn,hx,hy⟩ ⟨hm,hu,hv⟩
    have eq : n = m := hn.symm.trans hm
    subst m
    have ex := Holds.unique x u s hx hu
    have ey := Holds.unique y v s hy hv
    rw [ex,ey]

theorem ScalarFrame.frame {b : ℕ} {s t : Memory} (h : ScalarFrame b s t) :
    Frame (scalarBank b) s t :=
  ⟨fun _ _ => congrFun h.nat _, fun i hi => h.scalar i (fun e => hi (congrArg Bank.scalar e))⟩

end
end RealRAM
