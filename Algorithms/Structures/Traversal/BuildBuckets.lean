module
public import Algorithms.Structures.Traversal.BucketInsert

/-! Build a bucket table with an advancing node cursor. Only the
directory must be cleared initially. The payload and link columns
are required exactly on the nodes inserted so far. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi : ℕ} {s t : Data (model K less) r} {α β : Type}
    [DecidableEq α] [DecidableEq β] {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K}
    {key : β → α} {i : β} {xs : List β} {ptr one value link tag cost : Fin r}

structure Building (s : Data (model K less) r) (dir : α → ℕ) (slot label : β → ℕ)
    (weight : β → K) (key : β → α) (xs : List β) : Prop where
  heads : ∀ v, s.mem (dir v) = .inl (addressOf slot (front (Buckets.group key xs) v))
  nodes : ∀ i ∈ xs, Record.Packed s (slot i)
    [.inl (addressOf slot (Buckets.pointers key xs i)),.inl (label i),.inr (weight i)]

theorem Building.empty (h : ∀ v, s.mem (dir v) = .inl 0) :
    Building s dir slot label weight key [] := ⟨h,by simp⟩

theorem Building.keep (h : Building s dir slot label weight key xs)
    (space : Space w lo hi dir slot) (same : ∀ j, lo ≤ j → j < hi → t.mem j = s.mem j) :
    Building t dir slot label weight key xs := by
  refine ⟨fun v => (same _ (space.rows v).1 (space.rows v).2).trans (h.heads v),?_⟩
  intro i mem
  apply (h.nodes i mem).frame
  intro j low high
  have := space.nodes i
  simp only [List.length_cons,List.length_nil] at high
  exact same j (by omega) (by omega)

theorem Building.finish (h : Building s dir slot label weight key xs)
    (unique : xs.Nodup) (all : ∀ i, i ∈ xs) :
    Holds s dir slot label weight (Buckets.group key xs) (Buckets.pointers key xs) :=
  ⟨Buckets.linked_group _ unique,h.heads,fun i => (h.nodes i (all i)).1,
    fun i => (h.nodes i (all i)).2.1,fun i => (h.nodes i (all i)).2.2.1⟩

theorem Building.insert (h : Building s dir slot label weight key xs)
    (space : Space w lo hi dir slot) (new : i ∉ xs)
    (row : s.regs ptr = .inl (dir (key i))) (inc : s.regs one = .inl 1)
    (cell : s.regs value = .inl (slot i)) (word : s.regs tag = .inl (label i))
    (field : s.regs cost = .inr (weight i)) (fit : label i < 2^w)
    (free : [link,ptr,one,value,tag,cost].Nodup) :
    ∃ t, Exec w (BucketTable.insert ptr one value link tag cost) s t 8 ∧
      t.regs value = .inl (slot i+3) ∧ Building t dir slot label weight key (i::xs) ∧
      Frame (M := model K less) {link,value} (Set.Ico lo hi) s t := by
  have node := space.nodes i
  have range := space.rows (key i)
  have high := space.fit
  obtain ⟨t,go,last,head,data,fr⟩ := Record.link_advance [tag,cost] row inc cell (h.heads _)
    (space.bound _) (space.apart _ i) (by simp; omega)
    (show [tag,cost].map s.regs = [.inl (label i),.inr (weight i)] by simp [word,field])
    (by simp [Record.Valid,admissible,fit]) free
  refine ⟨t,go,last,⟨?_,?_⟩,fr.mono Set.Subset.rfl ?_⟩
  · intro v
    by_cases eq : v = key i
    · subst v; simpa [front,Buckets.group,addressOf] using head
    rw [fr.mem _ (by
      have ne := space.key.ne eq
      have := space.apart v i
      simp [ne,Set.mem_Ico]; omega),h.heads]
    simp [front,Buckets.group,eq]
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · simpa [Buckets.pointers,front] using data
    have ne : j ≠ i := fun eq => new (eq ▸ mem)
    rw [Buckets.pointers,Function.update_of_ne ne]
    apply (h.nodes j mem).frame
    intro a low upper
    have := space.separate ne
    have := space.apart (key i) j
    simp only [List.length_cons,List.length_nil] at upper
    exact fr.mem a (by simp [Set.mem_Ico]; omega)
  intro a ha
  simp [Set.mem_Ico] at ha ⊢
  omega

end RAMLib.Algebraic.BucketTable
