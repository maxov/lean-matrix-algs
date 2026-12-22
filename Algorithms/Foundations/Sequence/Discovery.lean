module
public import Algorithms.Foundations.Sequence.Chains
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! Depth-first search with one expansion per key. A stack of list
heads represents the pending work. A pop reinstates the successor
before the expansion of a newly visited key. -/
@[expose] public section
namespace RAMLib.Sequence
variable {V α β : Type}

structure Search (V α β : Type) where
  target : α → V
  expand : V → List α
  report : α → Option β

namespace Search

def push (a : Option α) (xs : List α) := a.toList ++ xs

inductive Pending (next : α → Option α) : List α → List α → Prop
  | empty : Pending next [] []
  | more {x xs hs} (rest : Pending next xs (push (next x) hs)) :
      Pending next (x::xs) (x::hs)

variable {next : α → Option α} {xs hs ys : List α}

theorem length_le (x : Option α) (hs : List α) : hs.length ≤ (push x hs).length := by
  simp [push]

theorem Pending.length (h : Pending next xs hs) : hs.length ≤ xs.length := by
  induction h with
  | empty => exact le_rfl
  | more _ ih => exact Nat.succ_le_succ ((length_le _ _).trans ih)

theorem Pending.prepend (h : Pending next xs hs) (links : Buckets.Chain next ys) :
    Pending next (ys ++ xs) (push ys.head? hs) := by
  induction ys with
  | nil => exact h
  | cons y ys ih =>
    apply Pending.more
    rw [links.1]
    exact ih links.2

theorem Pending.singletons (h : ∀ x ∈ xs, next x = none) : Pending next xs xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    apply Pending.more
    rw [h _ (.head _)]
    exact ih (fun y m => h y (.tail _ m))

variable [DecidableEq V] (P : Search V α β)

def visit : ℕ → Finset V → List α → List β
  | 0,_,_ => []
  | _+1,_,[] => []
  | n+1,A,x::xs =>
    let v := P.target x
    if v ∈ A then visit n A xs
    else push (P.report x) (visit n (insert v A) (P.expand v ++ xs))

variable [Fintype V]

def budget (A : Finset V) (xs : List α) :=
  xs.length + ∑ v ∈ Aᶜ, (P.expand v).length

theorem budget_hit (A : Finset V) (x : α) (xs : List α) :
    P.budget A (x::xs) = P.budget A xs + 1 := by
  unfold budget
  rw [List.length_cons]
  omega

theorem budget_new {A : Finset V} {x : α} (fresh : P.target x ∉ A) (xs : List α) :
    P.budget A (x::xs) =
      P.budget (insert (P.target x) A) (P.expand (P.target x) ++ xs) + 1 := by
  have eq : (insert (P.target x) A)ᶜ = Aᶜ.erase (P.target x) := by ext; simp
  have step := Finset.sum_erase_add (s := Aᶜ) (fun v => (P.expand v).length)
    (Finset.mem_compl.mpr fresh)
  rw [budget,budget,eq,List.length_cons,List.length_append]
  omega

end Search
end RAMLib.Sequence
