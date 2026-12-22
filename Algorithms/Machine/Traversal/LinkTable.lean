module
public import Algorithms.Machine.Traversal.Link
public import Algorithms.Machine.Traversal.StackLink
public import Algorithms.Machine.Algebraic.Column

/-! Scatter records with five data fields. The directory contains one for each empty bucket. The two input addresses identify the destination bucket and the new node. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.LinkTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α : Type} [DecidableEq V] [DecidableEq α] {w lo mid hi p : ℕ}
    {s t : Data real 24} {key : α → V} {dir : V → ℕ} {slot : α → ℕ}
    {fields : α → List (ℕ ⊕ ℝ)} {xs : List α} {x : α}

def entry (key : α → V) (dir : V → ℕ) (slot : α → ℕ) (fields : α → List (ℕ ⊕ ℝ)) (x : α) :=
  .inl (dir (key x)) :: .inl (slot x) :: fields x

structure Space (w lo mid hi : ℕ) (dir : V → ℕ) (slot : α → ℕ) (fields : α → List (ℕ ⊕ ℝ)) : Prop where
  lo_mid : lo ≤ mid
  mid_hi : mid ≤ hi
  bound : hi < 2^w
  one : 1 < 2^w
  rows : ∀ v, lo ≤ dir v ∧ dir v < mid
  nodes : ∀ x, mid ≤ slot x ∧ slot x+6 ≤ hi
  inj : Function.Injective dir
  apart : ∀ ⦃i j⦄, i ≠ j → slot i+6 ≤ slot j ∨ slot j+6 ≤ slot i
  size : ∀ x, (fields x).length = 5
  valid : ∀ x, Record.Valid w (fields x)

structure Holds (key : α → V) (dir : V → ℕ) (slot : α → ℕ) (fields : α → List (ℕ ⊕ ℝ))
    (xs : List α) (s : Data real 24) : Prop where
  heads : ∀ v, s.mem (dir v) = .inl (Stack.link slot (Buckets.group key xs v).head?)
  nodes : ∀ x ∈ xs, Record.Packed s (slot x)
    (.inl (Stack.link slot (Buckets.pointers key xs x)) :: fields x)

omit [DecidableEq V] [DecidableEq α] in
theorem Space.link (h : Space w lo mid hi dir slot fields) (a : Option α) :
    Stack.link slot a < 2^w := by
  cases a with
  | none => exact h.one
  | some i => exact (Nat.le_add_right _ 6).trans_lt ((h.nodes i).2.trans_lt h.bound)

omit [DecidableEq V] [DecidableEq α] in
theorem Space.entry (h : Space w lo mid hi dir slot fields) (key : α → V) (i : α) :
    Record.Valid w (LinkTable.entry key dir slot fields i) := by
  intro x hx
  have loc : slot i < 2^w := h.link (some i)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact decide_eq_true (((h.rows _).2.trans_le (h.nodes i).1).trans loc)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact decide_eq_true loc
  exact h.valid i _ hx

theorem Holds.keep (h : Holds key dir slot fields xs s) (mem : t.mem = s.mem) :
    Holds key dir slot fields xs t :=
  ⟨fun v => (congrFun mem _).trans (h.heads v),fun i hi =>
    (h.nodes i hi).frame (fun _ _ _ => congrFun mem _)⟩

def add : Code real 24 := Record.link 17 1 13 14 [16,8,9,10,11]

def regs : List (Fin 24) := [17,13,16,8,9,10,11]

def writes (dir : V → ℕ) (slot : α → ℕ) : Set ℕ :=
  {j | (∃ v, dir v = j) ∨ ∃ i, slot i ≤ j ∧ j < slot i+6}

omit [DecidableEq V] [DecidableEq α] in
theorem Space.range (h : Space w lo mid hi dir slot fields) :
    writes dir slot ⊆ Set.Ico lo hi := by
  intro j hj
  rcases hj with ⟨v,rfl⟩|⟨i,le,lt⟩
  · exact ⟨(h.rows v).1, (h.rows v).2.trans_le h.mid_hi⟩
  have := h.nodes i
  have := h.lo_mid
  exact ⟨by omega,by omega⟩

theorem Holds.add (h : Holds key dir slot fields xs s) (space : Space w lo mid hi dir slot fields)
    (nd : (x::xs).Nodup) (one : s.regs 1 = .inl 1)
    (vals : regs.map s.regs = entry key dir slot fields x) :
    ∃ t, Exec w LinkTable.add s t 14 ∧ Holds key dir slot fields (x::xs) t ∧
      Frame (M := real) {14,13} (writes dir slot) s t := by
  change s.regs 17 :: s.regs 13 :: ([16,8,9,10,11] : List (Fin 24)).map s.regs = _ at vals
  rw [entry,List.cons.injEq,List.cons.injEq] at vals
  have row := space.rows (key x)
  have loc := space.nodes x
  obtain ⟨t,run,head,out,fr⟩ := Record.link_spec (tmp := 14) [16,8,9,10,11]
    vals.1 one vals.2.1 (h.heads _) (space.link _) (row.2.trans_le loc.1)
    (loc.2.trans_lt space.bound) vals.2.2 (space.valid x) (by decide)
  refine ⟨t,run,⟨?_,?_⟩,fr.mono Set.Subset.rfl ?_⟩
  · intro v
    by_cases eq : v = key x
    · subst v
      simpa [Buckets.group,Stack.link] using head
    rw [fr.mem _ (by have := space.rows v; simp [space.inj.ne eq]; omega),h.heads]
    simp [Buckets.group,eq]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · simpa [Buckets.pointers] using out
    have ne : i ≠ x := fun e => (List.nodup_cons.mp nd).1 (e ▸ m)
    rw [Buckets.pointers,Function.update_of_ne ne]
    apply (h.nodes i m).frame
    intro j a b
    have := space.nodes i
    have := space.apart ne
    rw [List.length_cons,space.size] at b
    exact fr.mem _ (by simp; omega)
  intro j hj
  rcases hj with eq|mem
  · exact Or.inl ⟨key x,eq.symm⟩
  exact Or.inr ⟨x,mem⟩

end RAMLib.Algebraic.LinkTable
