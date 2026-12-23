module
public import Algorithms.Structures.Traversal.BucketTable

/-! Pack a directory and its three-cell records into a memory image. Addresses outside the table are unconstrained. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi : ℕ} {s t : Data (model K less) r} {α β : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {v : α} {i : β} {xs : List β} {d : K} {next : β → Option β}

def location (dir : α → ℕ) (slot : β → ℕ) : α ⊕ (β × Fin 3) → ℕ
  | .inl v => dir v
  | .inr (i,j) => slot i + j.val

theorem Space.inj (h : Space w lo hi dir slot) : Function.Injective (location dir slot) := by
  rintro (v|⟨i,j⟩) (u|⟨x,y⟩) eq
  · exact congrArg Sum.inl (h.key eq)
  · have := h.apart v x
    simp only [location] at eq
    omega
  · have := h.apart u i
    simp only [location] at eq
    omega
  simp only [location] at eq
  by_cases e : i = x
  · subst x
    have jy : j = y := Fin.ext (Nat.add_left_cancel eq)
    rw [jy]
  have := h.separate e
  omega

def content (slot label : β → ℕ) (weight : β → K) (q : Buckets α β)
    (next : β → Option β) : α ⊕ (β × Fin 3) → ℕ ⊕ K
  | .inl v => .inl (addressOf slot (q v).head?)
  | .inr (i,j) => if j.val = 0 then .inl (addressOf slot (next i))
      else if j.val = 1 then .inl (label i) else .inr (weight i)

def image (dir : α → ℕ) (slot label : β → ℕ) (weight : β → K) (q : Buckets α β)
    (next : β → Option β) : ℕ → ℕ ⊕ K :=
  Function.extend (location dir slot) (content slot label weight q next) (fun _ => .inl 0)

theorem of_image (space : Space w lo hi dir slot) (linked : q.Linked next)
    (mem : ∀ j, lo ≤ j → j < hi → s.mem j = image dir slot label weight q next j) :
    Holds s dir slot label weight q next := by
  have atKey (x) (low : lo ≤ location dir slot x) (high : location dir slot x < hi) :
      s.mem (location dir slot x) = content slot label weight q next x :=
    (mem _ low high).trans (space.inj.extend_apply _ _ x)
  refine ⟨linked,fun v => atKey (.inl v) (space.rows v).1 (space.rows v).2,?_,?_,?_⟩
  · intro i
    have := space.nodes i
    exact atKey (.inr (i,0)) this.1 (show slot i < hi by omega)
  · intro i
    have := space.nodes i
    exact atKey (.inr (i,1)) (show lo ≤ slot i+1 by omega) (show slot i+1 < hi by omega)
  intro i
  have := space.nodes i
  exact atKey (.inr (i,2)) (show lo ≤ slot i+2 by omega) this.2

end RAMLib.Algebraic.BucketTable
