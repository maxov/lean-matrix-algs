module
public import Algorithms.Structures.Sequence.SpineCarry

/-! Dispatch on the two optional pointers. A group of four
children overflows into two adjacent binary branches. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

def merge (i j k l : Fin 40) : Code real 40 :=
  .branch (belowLength 0 j)
    (.branch (belowLength 0 l) (overflow i j k l) (.seq (makeThree i j k) (output 15 0)))
    (.branch (belowLength 0 l) (.seq (makeThree i k l) (output 15 0))
      (.seq (makeTwo i k) (output 15 0)))

structure Inputs (a : Layout α) (s : State) (c : Carry α h) (i j : Fin 40) : Prop where
  ptr : s.regs i = .inl (first a c)
  more : s.regs j = .inl (second a c)

variable {i j k l : Fin 40} {r c : Carry α h}

theorem single_test (ok : Ready w b a g s) (r : Inputs a s (.one x) i j) :
    (belowLength 0 j).eval w s = some false := by
  have z := Nat.two_pow_pos w
  exact (wordLt_eval z z (show s.regs 0 = .inl 0 from ok.init.setup.zero) r.more).trans (by simp)

theorem double_test (ok : Ready w b a g s) (ht : h < b) (r : Inputs a s (.pair x y) i j) :
    (belowLength 0 j).eval w s = some true := by
  obtain ⟨p,f⟩ := address_fit ok.arena ht y
  exact (wordLt_eval (Nat.two_pow_pos w) f
    (show s.regs 0 = .inl 0 from ok.init.setup.zero) r.more).trans (by simp [p])

theorem merge_spec [DecidableEq α] (ok : Ready w b a g s) (ht : h < b)
    (lc : Group a g s c) (rc : Group a g s r) (left : Inputs a s c i j) (right : Inputs a s r k l)
    (ids : 24 ≤ j.val ∧ 24 ≤ k.val ∧ k.val < 32 ∧ 24 ≤ l.val ∧ l.val < 32)
    (nd : (groupKeys c ++ groupKeys r).Nodup)
    (len : (c.items++r.items).length < 2^b) :
    ∃ t f, ExecWithin w (merge i j k l) s t 207 ∧ CarryOut w b a g f s t (combine c r) := by
  cases c with
  | one x =>
    have no := single_test ok left
    cases r with
    | one y =>
      obtain ⟨v,f,e,out,keep⟩ := makeTwo_spec ok ht left.ptr right.ptr ids.2.1 lc rc nd len
      obtain ⟨u,run,done⟩ := output_one e out keep (by rwa [Tree.two_items])
      exact ⟨u,f,⟨107,by decide,.branch_neg no (.branch_neg (single_test ok right) run)⟩,done⟩
    | pair y z =>
      rw [group_one,group_pair] at nd
      obtain ⟨v,f,e,out,keep⟩ := makeThree_spec ok ht left.ptr right.ptr right.more
        ids.2.1 (by omega) lc rc.1 rc.2 nd len
      obtain ⟨u,run,done⟩ := output_one e out keep (by rwa [Tree.three_items])
      exact ⟨u,f,⟨139,by decide,.branch_neg no (.branch_pos (double_test ok ht right) run)⟩,done⟩
  | pair x y =>
    have yes := double_test ok ht left
    cases r with
    | one z =>
      rw [group_pair,group_one,List.append_assoc] at nd
      simp only [Carry.items,List.append_assoc] at len
      obtain ⟨v,f,e,out,keep⟩ := makeThree_spec ok ht left.ptr left.more right.ptr
        ids.1 ids.2.1 lc.1 lc.2 rc nd len
      obtain ⟨u,run,done⟩ := output_one e out keep (by rwa [Tree.three_items])
      exact ⟨u,f,⟨139,by decide,.branch_pos yes (.branch_neg (single_test ok right) run)⟩,done⟩
    | pair z w =>
      rw [group_pair,group_pair] at nd
      obtain ⟨u,f,e,out⟩ := overflow_spec ok ht left.ptr left.more right.ptr right.more ids
        lc.1 lc.2 rc.1 rc.2 nd len
      exact ⟨u,f,⟨207,le_rfl,.branch_pos yes (.branch_pos (double_test ok ht right) e)⟩,out⟩

end RAMLib.Algebraic.Spine
