module
public import Algorithms.Structures.Traversal.DiscoveryWrite

/-! The pending work and all unexpanded lists pay for the search. Each iteration, including the back edge, costs at most 36 instructions. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Discovery
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {V α β : Type} [DecidableEq V] {w n p : ℕ} {s t u : Data real 24}
variable {P : Search V α β} {l : Layout V α β} {A : Finset V}
    {x : α} {xs hs : List α} {ys : List (ℕ ⊕ ℝ)}

def test : Cond real 24 := belowLength 3 4
def choose : Code real 24 := .branch (belowLength 0 18) expand .skip
def walk : Code real 24 := .loop test (.seq readMark choose)

theorem Ready.guard (h : Ready P l A hs p ys s) (fit : Fits P l w) :
    test.eval w s = some (decide (0 < hs.length)) := by
  have cmp := wordLt_eval ((fit.upper.trans fit.endAt).trans_lt fit.bound)
    ((h.room.trans fit.endAt).trans_lt fit.bound) h.fixed.base h.stack.cursor
  simpa [test] using cmp

theorem Ready.stop (h : Ready P l A [] p ys s) (fit : Fits P l w) :
    ExecWithin w walk s s (n*36+2) := by
  have no : test.eval w s = some false := h.guard fit
  exact (show ExecWithin w walk s s 2 from .loop_exit no).mono (by omega)

theorem Ready.skip (h : Ready P l A hs p ys s)
    (head : s.regs 18 = .inl 0) : ExecWithin w choose s s 2 := by
  have test := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.fixed.zero head
  exact ⟨2,le_rfl,.branch_neg (test.trans (by simp)) .skip⟩

theorem Ready.take (h : Ready P l A hs p ys s) (fit : Fits P l w) (input : Loaded P l x s)
    (head : s.regs 18 = .inl (Stack.link l.addr (P.expand (P.target x)).head?))
    (space : l.low+4 ≤ p) (free : l.stack+hs.length < l.table)
    (room : l.stack+(Search.push (P.expand (P.target x)).head? hs).length ≤ l.table) :
    let zs := emit l (P.report x)
    ∃ t q, ExecWithin w choose s t 13 ∧
      Ready P l A (Search.push (P.expand (P.target x)).head? hs) q (zs ++ ys) t ∧
      q+zs.length = p ∧ Effect l s t := by
  have cmp := wordLt_eval (Nat.two_pow_pos w) (fit.link _).2 h.fixed.zero head
  obtain ⟨t,q,⟨n,le,run⟩,out,len,fr⟩ := h.expand fit input head space free room
  exact ⟨t,q,⟨n+1,by omega,.branch_pos (cmp.trans (congrArg some
    (decide_eq_true (fit.link _).1))) run⟩,out,len,fr⟩

def records (l : Layout V α β) (rs : List β) := rs.reverse.flatMap l.encode

omit [DecidableEq V] in
theorem records_push (l : Layout V α β) (x : Option β) (rs : List β) :
    records l (Search.push x rs) = records l rs ++ emit l x := by
  cases x <;> simp [records,Search.push,emit]

variable [Fintype V]

theorem Ready.walk (h : Ready P l A hs p ys s) (fit : Fits P l w)
    (pending : Search.Pending l.next xs hs) (fuel : P.budget A xs ≤ n)
    (out : l.low+4*n ≤ p) (stack : l.stack+n ≤ l.table) :
    let zs := records l (P.visit n A xs)
    ∃ t q, ExecWithin w Discovery.walk s t (n*36+2) ∧
      Output t q (zs ++ ys) ∧ q+zs.length = p ∧ l.low ≤ q ∧ Effect l s t := by
  induction n generalizing s p ys A xs hs with
  | zero =>
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by unfold Search.budget at fuel; omega)
    subst xs
    cases pending
    exact ⟨s,p,h.stop fit,h.out,rfl,h.low,.refl _⟩
  | succ n ih =>
    cases pending with
    | empty => exact ⟨s,p,h.stop fit,h.out,rfl,h.low,.refl _⟩
    | @more x xs hs rest =>
      have yes : test.eval w s = some true := h.guard fit
      obtain ⟨u,run,next,input,head,a⟩ := h.readMark fit
      have small : xs.length ≤ n := by
        rw [P.budget_hit] at fuel
        unfold Search.budget at fuel
        omega
      rw [Search.visit]
      dsimp only
      by_cases seen : P.target x ∈ A
      · rw [ite_eq_left seen]
        rw [Finset.insert_eq_of_mem seen] at next
        rw [lookup,ite_eq_left seen] at head
        rw [P.budget_hit] at fuel
        obtain ⟨t,q,last,res,len,lo,b⟩ := ih next rest (by omega) (by omega) (by omega)
        have iter := Cslib.Program.ExecWithin.loop_iter yes (run.seq (next.skip head)) last
        exact ⟨t,q,iter.mono (by rw [Nat.succ_mul]; omega),res,len,lo,a.trans b⟩
      rw [ite_eq_right seen,records_push,List.append_assoc,List.length_append]
      rw [lookup,ite_eq_right seen] at head
      rw [P.budget_new seen] at fuel
      have extend := rest.prepend (fit.linked (P.target x))
      have len := extend.length
      have short := rest.length
      have bound : (P.expand (P.target x) ++ xs).length ≤ n := by unfold Search.budget at fuel; omega
      obtain ⟨v,r,take,new,sum,b⟩ := next.take fit input head (by omega) (by omega) (by omega)
      have size : (emit l (P.report x)).length ≤ 4 := by
        cases eq : P.report x with
        | none => simp [emit]
        | some y => simp [emit,fit.report x y eq,item,fit.len]
      obtain ⟨t,q,last,res,eq,lo,c⟩ := ih new extend (by omega) (by omega) (by omega)
      have iter := Cslib.Program.ExecWithin.loop_iter yes (run.seq take) last
      exact ⟨t,q,iter.mono (by rw [Nat.succ_mul]; omega),res,by omega,lo,(a.trans b).trans c⟩

end RAMLib.Algebraic.Discovery
