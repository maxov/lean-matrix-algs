module
public import Algorithms.Structures.Traversal.Link
public import Algorithms.Structures.Traversal.BucketTable

/-! Insert a fresh record, preserving other linked stacks and both payload columns. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi : ℕ} {s t : Data (model K less) r} {α β : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {v : α} {i : β} {xs : List β} {d : K} {next : β → Option β}
    {ptr one value link tag cost : Fin r} {a : ℕ} {key : β → α}

variable [DecidableEq α] [DecidableEq β]

theorem Holds.prepend (h : Holds s dir slot label weight (Buckets.group key xs)
    (Buckets.pointers key xs)) (space : Space w lo hi dir slot)
    (nd : (i::xs).Nodup) (head : t.mem (dir (key i)) = .inl (slot i))
    (out : Record.Packed t (slot i)
      [.inl (addressOf slot (front (Buckets.group key xs) (key i))),.inl a,.inr d])
    (same : ∀ j, j ≠ dir (key i) → j < slot i ∨ slot i + 2 < j → t.mem j = s.mem j) :
    Holds t dir slot (Function.update label i a) (Function.update weight i d)
      (Buckets.group key (i::xs)) (Buckets.pointers key (i::xs)) := by
  refine ⟨Buckets.linked_group _ nd,?_,?_,?_,?_⟩
  · intro v
    by_cases e : v = key i
    · subst v; simpa [front,Buckets.group,addressOf] using head
    rw [same _ (space.key.ne e) (.inl (space.apart v i)),h.heads]
    simp [front,Buckets.group,e]
  · intro j
    by_cases e : j = i
    · subst j; simpa [Buckets.pointers,front] using out.1
    have sep := space.separate e
    rw [same _ (space.apart _ j).ne' (by omega),h.links]
    simp [Buckets.pointers,e]
  · intro j
    by_cases e : j = i
    · subst j; simpa [tagAt] using out.2.1
    have sep := space.separate e
    have := space.apart (key i) j
    rw [same _ (by unfold tagAt; omega) (by unfold tagAt; omega),h.tags,Function.update_of_ne e]
  intro j
  by_cases e : j = i
  · subst j; simpa [valueAt] using out.2.2.1
  have sep := space.separate e
  have := space.apart (key i) j
  rw [same _ (by unfold valueAt; omega) (by unfold valueAt; omega),h.values,Function.update_of_ne e]

def insert (ptr one value link tag cost : Fin r) : Code (model K less) r :=
  Record.link ptr one value link [tag,cost]

theorem Holds.insert (h : Holds s dir slot label weight (Buckets.group key xs)
    (Buckets.pointers key xs)) (space : Space w lo hi dir slot)
    (nd : (i::xs).Nodup) (row : s.regs ptr = .inl (dir (key i))) (inc : s.regs one = .inl 1)
    (cell : s.regs value = .inl (slot i)) (word : s.regs tag = .inl a)
    (field : s.regs cost = .inr d) (fit : a < 2^w) (free : [link,ptr,one,value,tag,cost].Nodup) :
    ∃ t, Exec w (BucketTable.insert ptr one value link tag cost) s t 8 ∧
      Holds t dir slot (Function.update label i a) (Function.update weight i d)
        (Buckets.group key (i::xs)) (Buckets.pointers key (i::xs)) ∧
      Frame (M := model K less) {link,value} (Set.Ico lo hi) s t := by
  have node := space.nodes i
  have range := space.rows (key i)
  have before := space.apart (key i) i
  have high := space.fit
  obtain ⟨t,run,head,out,fr⟩ := Record.link_spec [tag,cost] row inc cell (h.heads _)
    (space.bound _) before (by simp; omega)
    (show [tag,cost].map s.regs = [.inl a,.inr d] by simp [word,field])
    (by simp [Record.Valid,admissible,fit]) free
  refine ⟨t,run,h.prepend space nd head out ?_,fr.mono Set.Subset.rfl ?_⟩
  · intro j ne sep
    exact fr.mem _ (by simp; omega)
  intro j hj
  simp at hj ⊢
  omega

end RAMLib.Algebraic.BucketTable
