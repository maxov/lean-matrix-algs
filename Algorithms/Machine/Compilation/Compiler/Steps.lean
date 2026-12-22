import Algorithms.Machine.Compilation.Compiler.Link

/-! Exact iteration counts of the deterministic machine. A stack
interface allows arbitrary continuation labels in the same table. -/
namespace BitComplexity.Wire
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}
variable {s u v : Stacks} {a b : ℕ}

def Stacks.tapes (s : Stacks) : Fin 3 → Word := ![s.data,s.l,s.r]

def table (t : Q → Row Q) : Stack.Table 3 Bool Q :=
  fun q input => match input with
  | some b => fun _ => ⟨1,![.keep,.push b,.keep],some q,none⟩
  | none => t q

def boundary (w : Word) : Fin (w.length+2) := ⟨w.length+1,by omega⟩

def mount (w : Word) (i : Q) (s : Stacks) :=
  Stack.cfg (some i) (boundary w) s.tapes

theorem blank (w : Word) (i : Q) (x : Fin 3 → Word) :
    (Stack.cfg (some i) (boundary w) x).inputSymbol = none :=
  Turing.inputSymbol_eq_none_of_boundary (.inr rfl)

def Steps (t : Q → Row Q) (i : Q) (s : Stacks) (j : Q) (u : Stacks) (a : ℕ) : Prop :=
  ∀ start w, (Stack.machine start (table t)).runFrom (mount w i s) a = mount w j u

namespace Steps

theorem refl : Steps t i s i s 0 := fun _ _ => rfl

theorem seq (x : Steps t i s j u a) (y : Steps t j u k v b) :
    Steps t i s k v (a+b) := by
  intro start w
  unfold Turing.MultiTapeTM.runFrom
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact (congrArg _ (x start w)).trans (y start w)

theorem two {d l r : Stack.Edit Bool}
    (eq : t i (fun n => (s.tapes n).head?) = edits j d l r)
    (data : d.Changes s.data u.data) (left : l.Changes s.l u.l) (right : r.Changes s.r u.r) :
    Steps t i s j u 2 := by
  intro start w
  have change : ∀ n, (edits j d l r).edits n |>.Changes (s.tapes n) (u.tapes n) := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨data,left,right⟩
  have h := Stack.two (s := i) (p := boundary w) (a := edits j d l r) (x := s.tapes) (y := u.tapes)
    start (table t) (by rw [blank]; exact eq) change
  exact h.trans (by simp [mount,edits])

theorem route_bit {m : Route} {yes no : Q} (row : t i = send m yes no)
    (b : Bool) (d l r : Word) :
    Steps t i ⟨b::d,l,r⟩ (if b then yes else no) (route m [b] ⟨d,l,r⟩) 2 := by
  cases m <;> simp only [route] <;>
    refine two (by rw [row]; rfl) ?_ ?_ ?_
  all_goals first | exact .keep _ | exact .pop _ _ | exact .push _ _

end Steps

end
end BitComplexity.Wire
