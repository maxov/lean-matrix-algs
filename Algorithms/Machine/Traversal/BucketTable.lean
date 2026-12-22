module
public import Algorithms.Foundations.Sequence.Chains
public import Algorithms.Machine.Algebraic.Column

/-! A directory of linked stacks. Each node contains a successor, a word payload and a field weight. -/
@[expose] public section
namespace RAMLib.Algebraic.BucketTable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w lo hi : ℕ} {s t : Data (model K less) r} {α β : Type}
    {dir : α → ℕ} {slot label : β → ℕ} {weight : β → K} {q : Buckets α β}
    {v : α} {i : β} {xs : List β} {d : K} {next : β → Option β}

def addressOf (slot : β → ℕ) (x : Option β) := (x.map slot).getD 0
def front (q : Buckets α β) (v : α) := (q v).head?
def tagAt (slot : β → ℕ) (i : β) := slot i + 1
def valueAt (slot : β → ℕ) (i : β) := slot i + 2

structure Space (w lo hi : ℕ) (dir : α → ℕ) (slot : β → ℕ) : Prop where
  fit : hi < 2^w
  key : Function.Injective dir
  rows : ∀ v, lo ≤ dir v ∧ dir v < hi
  nodes : ∀ i, lo ≤ slot i ∧ slot i + 2 < hi
  apart : ∀ v i, dir v < slot i
  separate : ∀ ⦃i j⦄, i ≠ j → slot i+2 < slot j ∨ slot j+2 < slot i

theorem Space.bound (h : Space w lo hi dir slot) (x : Option β) :
    addressOf slot x < 2^w := by
  cases x with
  | none => exact Nat.two_pow_pos _
  | some i => exact (Nat.le_add_right _ 2).trans_lt ((h.nodes i).2.trans h.fit)

structure Holds (s : Data (model K less) r) (dir : α → ℕ) (slot label : β → ℕ)
    (weight : β → K) (q : Buckets α β) (next : β → Option β) : Prop where
  linked : q.Linked next
  heads : Column s dir (fun y => .inl (addressOf slot y)) (front q)
  links : Column s slot (fun y => .inl (addressOf slot y)) next
  tags : Column s (tagAt slot) Sum.inl label
  values : Column s (valueAt slot) Sum.inr weight

theorem Holds.keep (h : Holds s dir slot label weight q next)
    (space : Space w lo hi dir slot)
    (mem : ∀ j, lo ≤ j → j < hi → t.mem j = s.mem j) :
    Holds t dir slot label weight q next := by
  refine ⟨h.linked,h.heads.keep (fun v => mem _ (space.rows v).1 (space.rows v).2),
    h.links.keep ?_,h.tags.keep ?_,h.values.keep ?_⟩
  all_goals
    intro i
    have := space.nodes i
    simp only [tagAt,valueAt]
    exact mem _ (by omega) (by omega)

theorem Holds.pop [DecidableEq α] {ptr src : Fin r}
    (h : Holds s dir slot label weight q next) (space : Space w lo hi dir slot)
    (head : q v = i::xs) (addr : s.regs ptr = .inl (dir v))
    (link : s.regs src = .inl (addressOf slot (next i))) :
    ∃ t, Exec w (.op (.store ptr src)) s t 1 ∧ Holds t dir slot label weight (q.pop v) next ∧
      Frame (M := model K less) ∅ {dir v} s t := by
  obtain ⟨t,run,heads,fr⟩ := h.heads.store (v := next i) space.key addr link
    ((space.rows v).2.trans space.fit) (decide_eq_true (space.bound _))
  have eq : front (q.pop v) = Function.update (front q) v (next i) := by
    funext u
    by_cases e : u = v
    · subst u; simp [front,Buckets.pop,head,h.linked.read head]
    simp [front,Buckets.pop,e]
  rw [← eq] at heads
  refine ⟨t,run,⟨h.linked.pop v,heads,h.links.frame fr ?_,h.tags.frame fr ?_,
    h.values.frame fr ?_⟩,fr⟩
  all_goals
    intro j
    have := space.apart v j
    simp [tagAt,valueAt]; omega

theorem Holds.update [DecidableEq β] {ptr src : Fin r}
    (h : Holds s dir slot label weight q next) (space : Space w lo hi dir slot)
    (addr : s.regs ptr = .inl (valueAt slot i)) (value : s.regs src = .inr d) :
    ∃ t, Exec w (.op (.store ptr src)) s t 1 ∧
      Holds t dir slot label (Function.update weight i d) q next ∧
      Frame (M := model K less) ∅ {valueAt slot i} s t := by
  have inj : Function.Injective (valueAt slot) := by
    intro x y eq
    by_contra ne
    have := space.separate ne
    unfold valueAt at eq
    omega
  obtain ⟨t,run,vals,fr⟩ := h.values.store inj addr value ((space.nodes i).2.trans space.fit) rfl
  refine ⟨t,run,⟨h.linked,h.heads.frame fr ?_,h.links.frame fr ?_,h.tags.frame fr ?_,vals⟩,fr⟩
  · intro v
    have := space.apart v i
    simp [valueAt]; omega
  all_goals
    intro j
    simp [tagAt,valueAt]
    by_cases e : i = j
    · subst j; omega
    have := space.separate e
    omega

end RAMLib.Algebraic.BucketTable
