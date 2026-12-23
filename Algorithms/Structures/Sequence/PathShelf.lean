module
public import Algorithms.Structures.Sequence.PathSplice

/-! Represent a shelf by the live records of each path. Entries at obsolete addresses may be reused. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

variable {A B : Shelf α} {stop : ℕ}

def StoredAt (a : Layout α) (b : ℕ) (g : Guide α) (s : Spine.State) (A : Shelf α) (v : α) :=
  ∃ r : Rope α, v ∈ r.keys ∧ A.Holds r ∧ Sized b r ∧ Resident a g s r

def Stores (a : Layout α) (b : ℕ) (g : Guide α) (s : Spine.State) (A : Shelf α) :=
  ∀ v, StoredAt a b g s A v

theorem Stores.frame (store : Stores a b g s A) (mem : t.mem = s.mem) : Stores a b g t A := by
  intro k
  obtain ⟨r,m,h,size,ok⟩ := store k
  exact ⟨r,m,h,size,ok.frame mem⟩

theorem Stores.read (store : Stores a b g s A) (h : A.Holds r) (fit : Sized b r) :
    Resident a g s r := by
  cases r with
  | empty => exact empty
  | full c =>
    obtain ⟨z,m,hz,size,ok⟩ := store c.tree.key
    have eq := h.fetch_mem (x := c.tree.key) c.tree.key_mem fit.items
    rw [hz.fetch_mem m size.items] at eq
    exact eq ▸ ok

/-- Each changed vertex must bring along its entire former path.
This permits replacing any number of whole paths in one step. -/
theorem Stores.update (store : Stores a b g s A) (eff : Effect a b xs g f s t p stop)
    (keep : A.Keeps B xs)
    (whole : ∀ v ∈ xs, ∃ r : Rope α, v ∈ r.keys ∧ A.Holds r ∧ Sized b r ∧ r.keys ⊆ xs)
    (new : ∀ v ∈ xs, StoredAt a b f t B v) :
    Stores a b f t B := by
  intro k
  by_cases inside : k ∈ xs
  · exact new k inside
  obtain ⟨r,m,h,sz,ok⟩ := store k
  have dis : r.keys.Disjoint xs := by
    intro v hv hit
    obtain ⟨l,mem,hold,len,sub⟩ := whole v hit
    have eq := (h.fetch_mem hv sz.items).symm.trans (hold.fetch_mem mem len.items)
    exact inside (sub (eq ▸ m))
  exact ⟨r,m,keep h (fun _ hx => dis hx),sz,ok.keep eff sz dis⟩

structure Live (w b : ℕ) (a : Layout α) (A : Shelf α) (s : Spine.State) (p : ℕ) : Prop where
  valid : ∃ g, Ready w b a g s ∧ Stores a b g s A
  stack : s.regs 24 = .inl p
  low : limit a b ≤ p
  room : p+4*b < 2^w

end RAMLib.Algebraic.PathStore
