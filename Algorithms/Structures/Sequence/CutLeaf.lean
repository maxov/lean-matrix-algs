module
public import Algorithms.Structures.Sequence.CutUp

/-! At the leaf, remove its old parent link and put the leaf on the indicated side. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def leaf : Code real 40 :=
  .seq (call detach) <| .branch (belowLength 0 34)
    (.seq (.op (.copy 35 15)) (.op (.copy 36 0)))
    (.seq (.op (.copy 35 0)) (.op (.copy 36 15)))

theorem leaf_spec [DecidableEq α] {x : Tree α 0} (ok : Ready w b a g s)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x)) (pos : s.regs 34 = .inl i)
    (sp : s.regs 24 = .inl p) (ht : 0 < b) (fit : i < 2^w) :
    ∃ t f, ExecWithin w leaf s t 11 ∧
      Returned w b a g f s t p (p+2*b) x.keys (x.divide i) := by
  obtain ⟨v,f,run,out⟩ := detach_spec (x := x) ok tree ht ptr
  obtain ⟨u,e,eq,keep⟩ := invoke run
  subst v
  have ready : Ready w b a f u := out.bank
  have zero : u.regs 0 = .inl 0 := ready.init.setup.zero
  have point : u.regs 15 = .inl (address a x) := out.ptr
  have test := wordLt_eval (Nat.two_pow_pos w) fit zero ((keep 34 (by decide)).trans pos)
  have good := (address_fit ok.arena ht x).2
  let final (m n : ℕ) := (u.set 35 (.inl m)).set 36 (.inl n)
  have bank (m n : ℕ) : Ready w b a f (final m n) :=
    startCall (startCall ready 35 (by decide) (by decide) _) 36 (by decide) (by decide) _
  have regs (m n : ℕ) (j : Fin 40) (hj : j = 33 ∨ j = 39) :
      (final m n).regs j = s.regs j := by
    simp [final,Data.set,show j ≠ 36 by omega,show j ≠ 35 by omega,keep j (by omega)]
  have index : (Rope.pack x).Indexed f := ⟨out.present.inner,out.root⟩
  have edits (m n : ℕ) : Effect a b x.keys g f s (final m n) p (p+2*b) :=
    (Effect.ofEdits (t := u) out.edits).trans (Effect.same (t := final m n) rfl)
  have hp := (keep 24 (by decide)).trans sp
  rw [Tree.divide]
  split
  next hi =>
    refine ⟨final 0 (address a x),f,⟨11,le_rfl,e.seq (.branch_neg (test.trans (by simp [hi]))
      ((exec_copy zero (Nat.two_pow_pos w)).seq (exec_copy (n := address a x) (by exact point) good)))⟩,
      ⟨⟨bank _ _,trivial,?_,trivial,index,rfl,rfl,hp⟩,edits _ _,regs _ _⟩⟩
    exact Present.frame out.present rfl
  next hi =>
    have gt : 0 < i := Nat.pos_of_ne_zero hi
    refine ⟨final (address a x) 0,f,⟨10,by decide,e.seq (.branch_pos (test.trans (by simp [gt]))
      ((exec_copy point good).seq (exec_copy (n := 0) (by exact zero) (Nat.two_pow_pos w))))⟩,
      ⟨⟨bank _ _,?_,trivial,index,trivial,rfl,rfl,hp⟩,edits _ _,regs _ _⟩⟩
    exact Present.frame out.present rfl

end RAMLib.Algebraic.PathCut
