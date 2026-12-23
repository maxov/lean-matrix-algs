module
public import Algorithms.Structures.Sequence.Fragments

/-! Concatenate two fragments. If exactly one is present it
becomes a root without a traversal. Empty operands use address zero. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

def cat : Code real 40 :=
  .branch (belowLength 0 27)
    (.branch (belowLength 0 15) joinTrees (.seq (.op (.copy 15 27)) (call detach)))
    (.branch (belowLength 0 15) (call detach) .skip)

variable [DecidableEq α] {l r : Rope α}

theorem single_spec {c : Chunk α} (ok : Ready w b a g s) (sp : s.regs 24 = .inl p)
    (bottom : s.regs 25 = .inl p) (held : Held a g s (.full c)) (size : Sized b (.full c))
    (ptr : s.regs 15 = .inl (address a c.tree)) :
    ∃ t f, Exec w (call detach) s t 7 ∧ Complete w b a g f s t p (.full c) := by
  obtain ⟨v,f,run,out⟩ := detach_spec (x := c.tree) ok held size.height ptr
  obtain ⟨t,e,eq,keep⟩ := invoke run
  subst v
  exact ⟨t,f,e,⟨out.bank,out.present,⟨out.present.inner,out.root⟩,out.ptr,
    .ofEdits out.edits,(keep 24 (by decide)).trans sp,(keep 25 (by decide)).trans bottom,
    fun i hi => keep i (by omega)⟩⟩

theorem cat_spec (ok : Ready w b a g s) (sp : s.regs 24 = .inl p) (bottom : s.regs 25 = .inl p)
    (low : limit a b ≤ p) (room : p+2*b < 2^w)
    (left : s.regs 27 = .inl (rootAddr a l)) (right : s.regs 15 = .inl (rootAddr a r))
    (lh : Held a g s l) (rh : Held a g s r)
    (nd : (l.keys++r.keys).Nodup) (len : (l.keys++r.keys).length < 2^b) :
    ∃ t f, ExecWithin w cat s t (275*b+12) ∧ Complete w b a g f s t p (l.cat r).1 := by
  have size := len
  rw [List.length_append] at size
  have sl : Sized b l := by unfold Sized; omega
  have sr : Sized b r := by unfold Sized; omega
  have z : s.regs 0 = .inl 0 := ok.init.setup.zero
  have a1 := wordLt_eval (Nat.two_pow_pos w) (sl.addr ok.arena) z left
  have a2 := wordLt_eval (Nat.two_pow_pos w) (sr.addr ok.arena) z right
  cases l with
  | empty =>
    have no := a1.trans (by simp [rootAddr] : some (decide (0 < rootAddr a .empty)) = some false)
    cases r with
    | empty =>
      exact ⟨s,g,⟨4,by omega,.branch_neg no (.branch_neg (a2.trans (by simp [rootAddr])) .skip)⟩,
        ⟨ok,trivial,trivial,right,.same rfl,sp,bottom,fun _ _ => rfl⟩⟩
    | full c =>
      have pos := (address_fit ok.arena sr.height c.tree).1
      obtain ⟨t,f,e,out⟩ := single_spec ok sp bottom rh sr right
      exact ⟨t,f,⟨10,by omega,.branch_neg no (.branch_pos (a2.trans (by simp [rootAddr,pos])) e)⟩,out⟩
  | full c =>
    have pos := (address_fit ok.arena sl.height c.tree).1
    have yes := a1.trans (by simp [rootAddr,pos] :
      some (decide (0 < rootAddr a (.full c))) = some true)
    cases r with
    | empty =>
      let d := s.set 15 (.inl (address a c.tree))
      have ready : Ready w b a g d := startCall ok 15 (by decide) (by decide) _
      obtain ⟨t,f,e,out⟩ := single_spec ready sp bottom (Held.frame lh rfl) sl rfl
      exact ⟨t,f,⟨11,by omega,.branch_pos yes (.branch_neg (a2.trans (by simp [rootAddr]))
        ((exec_copy left (sl.addr ok.arena)).seq e))⟩,out.before rfl
          (fun i hi => by simp [d,Data.set,show i ≠ 15 by omega])⟩
    | full d =>
      have pos' := (address_fit ok.arena sr.height d.tree).1
      have args : Enter w b a g s p c.tree d.tree := ⟨ok,lh,rh,left,right,bottom,sp⟩
      have fit : (c.tree.items++d.tree.items).length < 2^b := by
        change ((Rope.full c).items++(Rope.full d).items).length < _
        simpa only [Rope.keys,List.length_append,List.length_map] using len
      obtain ⟨t,f,⟨n,le,e⟩,out⟩ := join_spec args nd fit low room
      exact ⟨t,f,⟨n+1+1,by omega,.branch_pos yes (.branch_pos (a2.trans (by simp [rootAddr,pos'])) e)⟩,
        ⟨out.ready,out.tree,⟨out.tree.inner,out.root⟩,out.ptr,⟨out.edits,out.upper⟩,
          out.sp,out.base.trans bottom,out.fixed⟩⟩

end RAMLib.Algebraic.Spine
