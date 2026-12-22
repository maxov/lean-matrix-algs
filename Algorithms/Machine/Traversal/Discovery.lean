module
public import Algorithms.Machine.Algebraic.Column
public import Algorithms.Machine.Traversal.StackLink
public import Algorithms.Machine.Record.Prepend
public import Algorithms.Machine.Record.Fold

/-! A mutable directory, a stack of pending list heads, and read-only event records. Newly accepted records grow downward from the directory. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Discovery
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α β : Type} {w n p : ℕ} {s t u : Data real 24}

structure Layout (V α β : Type) where
  low : ℕ
  dir : ℕ
  stack : ℕ
  table : ℕ
  high : ℕ
  index : V → ℕ
  addr : α → ℕ
  next : α → Option α
  payload : α → List (ℕ ⊕ ℝ)
  encode : β → List (ℕ ⊕ ℝ)

variable {P : Search V α β} {l : Layout V α β} {A : Finset V}
    {x : α} {xs hs : List α} {ys : List (ℕ ⊕ ℝ)}

def flag (x : Option β) : ℕ := if x.isSome then 1 else 0

def item (P : Search V α β) (l : Layout V α β) (x : α) : List (ℕ ⊕ ℝ) :=
  .inl (l.index (P.target x)) :: l.payload x

def row (P : Search V α β) (l : Layout V α β) (x : α) : List (ℕ ⊕ ℝ) :=
  .inl (Stack.link l.addr (l.next x)) :: .inl (flag (P.report x)) :: item P l x

structure Fits (P : Search V α β) (l : Layout V α β) (w : ℕ) : Prop where
  lo : l.low ≤ l.dir
  middle : l.dir ≤ l.stack
  upper : l.stack ≤ l.table
  endAt : l.table ≤ l.high
  bound : l.high < 2^w
  one : 1 < 2^w
  inj : Function.Injective l.index
  dir : ∀ v, l.dir+l.index v < l.stack
  loc : ∀ x, l.table ≤ l.addr x ∧ 1 < l.addr x ∧ l.addr x+6 ≤ l.high
  linked : ∀ v, Buckets.Chain l.next (P.expand v)
  len : ∀ x, (l.payload x).length = 3
  valid : ∀ x, Record.Valid w (l.payload x)
  report : ∀ x y, P.report x = some y → l.encode y = item P l x

theorem Fits.addr (h : Fits P l w) (x : α) : 1 < l.addr x ∧ l.addr x < 2^w :=
  ⟨(h.loc x).2.1,(Nat.le_add_right _ _).trans_lt ((h.loc x).2.2.trans_lt h.bound)⟩

theorem Fits.link (h : Fits P l w) (a : Option α) :
    0 < Stack.link l.addr a ∧ Stack.link l.addr a < 2^w := by
  cases a with
  | none => exact ⟨Nat.zero_lt_one,h.one⟩
  | some a => exact ⟨Nat.lt_trans Nat.zero_lt_one (h.addr a).1,(h.addr a).2⟩

theorem Fits.cell (h : Fits P l w) (v : V) : l.dir+l.index v < 2^w :=
  (h.dir v).trans_le h.upper |>.trans_le h.endAt |>.trans h.bound

theorem Fits.row_valid (h : Fits P l w) (x : α) : Record.Valid w (row P l x) := by
  have idx := h.cell (P.target x)
  have bit : flag (P.report x) < 2^w := by
    have := h.one
    unfold flag
    split <;> omega
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact decide_eq_true (h.link _).2
  rcases List.mem_cons.mp hv with rfl|hv
  · exact decide_eq_true bit
  rcases List.mem_cons.mp hv with rfl|hv
  · exact decide_eq_true (by omega)
  exact h.valid x v hv

structure Fixed (P : Search V α β) (l : Layout V α β) (s : Data real 24) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  dir : s.regs 2 = .inl l.dir
  base : s.regs 3 = .inl l.stack
  table : ∀ x, Record.Packed s (l.addr x) (row P l x)

def lookup [DecidableEq V] (P : Search V α β) (l : Layout V α β) (A : Finset V) (v : V) :=
  if v ∈ A then 0 else Stack.link l.addr (P.expand v).head?

def Directory [DecidableEq V] (P : Search V α β) (l : Layout V α β) (A : Finset V) (s : Data real 24) :=
  Column s (fun v => l.dir+l.index v) Sum.inl (lookup P l A)

def Output (s : Data real 24) (p : ℕ) (ys : List (ℕ ⊕ ℝ)) :=
  s.regs 7 = .inl p ∧ OutputsSlice s.mem p ys

def StackAt (l : Layout V α β) (hs : List α) (s : Data real 24) :=
  Stack.Holds (Sum.inl ∘ l.addr) s 4 l.stack hs

def scratch : Set (Fin 24) := {4,7,8,9,10,11,13,14,16,17,18}

abbrev Effect (l : Layout V α β) := Frame (M := real) scratch (Set.Ico l.low l.table)

theorem Fixed.keep (h : Fixed P l s) (fit : Fits P l w) (e : Effect l s t) : Fixed P l t := by
  refine ⟨(e.reg _ (by unfold scratch; decide)).trans h.zero,
    (e.reg _ (by unfold scratch; decide)).trans h.one,
    (e.reg _ (by unfold scratch; decide)).trans h.dir,
    (e.reg _ (by unfold scratch; decide)).trans h.base,fun x => (h.table x).frame ?_⟩
  intro j lo _
  exact e.mem j (fun bad => bad.2.not_ge ((fit.loc x).1.trans lo))

end RAMLib.Algebraic.Discovery
