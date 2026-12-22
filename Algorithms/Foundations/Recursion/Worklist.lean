module
public import Algorithms.Foundations.Recursion.TailRec
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A depth-first traversal emits a list and schedules more work at
the front of the pending stack. Bound the total charge by assigning
credit to each entry. Only the stack needs to be tested at runtime. -/
@[expose] public section
namespace RAMLib
open List

structure Worklist (α β : Type*) where
  expand : α → List α × List β
  credit : α → ℕ
  decreases : ∀ x, ((expand x).1.map credit).sum < credit x

namespace Worklist
variable {α β : Type*} (w : Worklist α β)

abbrev State (α β : Type*) := List α × List β

def step : State α β → State α β
  | ([],ys) => ([],ys)
  | (x::xs,ys) => ((w.expand x).1 ++ xs,ys ++ (w.expand x).2)

def loop : TailRec (State α β) where
  more s := !s.1.isEmpty
  next := w.step
  rank s := (s.1.map w.credit).sum
  decrease := by
    rintro ⟨_|⟨x,xs⟩,ys⟩ h
    · contradiction
    simpa only [step,map_append,sum_append,map_cons,sum_cons] using
      Nat.add_lt_add_right (w.decreases x) ((xs.map w.credit).sum)

def start (x : α) : State α β := ([x],[])

def charge (f : α → ℕ) : State α β → ℕ
  | ([],_) => 0
  | (x::_,_) => f x

theorem total (f : α → ℕ) (pay : ∀ x, f x + ((w.expand x).1.map w.credit).sum ≤ w.credit x)
    (x : α) : w.loop.total (charge f) (start x) ≤ w.credit x := by
  have bound (s : State α β) : w.loop.total (charge f) s ≤ w.loop.rank s := by
    induction s using TailRec.finish.induct w.loop with
    | case1 s go ih =>
      rw [TailRec.total,dite_eq_left go]
      apply le_trans (Nat.add_le_add_left ih _)
      rcases s with ⟨_|⟨a,as⟩,ys⟩
      · contradiction
      simp only [charge,loop,step,map_append,sum_append,map_cons,sum_cons,← Nat.add_assoc]
      exact Nat.add_le_add_right (pay a) _
    | case2 s done => simp [TailRec.total,done]
  simpa [loop,start] using bound (start x)

theorem finish (result : α → List β)
    (unfolding : ∀ x, result x = (w.expand x).2 ++ (w.expand x).1.flatMap result)
    (x : α) : w.loop.finish (start x) = ([],result x) := by
  let P (s : State α β) := s.2 ++ s.1.flatMap result = result x
  have ok := w.loop.invariant P (by
    rintro ⟨_|⟨a,as⟩,ys⟩ go eq
    · contradiction
    change P (w.step (a::as,ys))
    simp only [P,step,flatMap_append,append_assoc]
    simpa only [P,flatMap_cons,unfolding a,append_assoc] using eq)
    (start x) (by simp [P,start])
  have done := w.loop.stops (start x)
  generalize w.loop.finish (start x) = s at done ok ⊢
  rcases s with ⟨_|⟨a,as⟩,ys⟩
  · simpa [P] using ok
  contradiction

/-- A frame must leave space for every deeper frame that can precede it. -/
def Fits (height : α → ℕ) (limit : ℕ) : List α → Prop
  | [] => True
  | x::xs => height x + xs.length ≤ limit ∧ Fits height limit xs

theorem Fits.length {h : α → ℕ} {d : ℕ} {xs : List α} (ok : Fits h d xs) :
    xs.length ≤ d+1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [Fits] at ok
    rw [List.length_cons]
    omega

theorem Fits.pair {h : α → ℕ} {d : ℕ} {xs : List α} {x l r : α}
    (ok : Fits h d (x::xs)) (left : h l < h x) (right : h r ≤ h x) :
    Fits h d (l::r::xs) := by
  rw [Fits] at ok
  rw [Fits,Fits,List.length_cons]
  exact ⟨by omega,by omega,ok.2⟩

theorem bounded_step {height : α → ℕ} {d : ℕ}
    (push : ∀ x xs, Fits height d (x::xs) → Fits height d ((w.expand x).1 ++ xs))
    {s : State α β} (ok : Fits height d s.1) : Fits height d (w.loop.next s).1 := by
  rcases s with ⟨_|⟨x,xs⟩,ys⟩
  · trivial
  exact push x xs ok

end Worklist
end RAMLib
