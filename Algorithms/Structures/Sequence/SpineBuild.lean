module
public import Algorithms.Structures.Sequence.SpineDown

/-! Branch subroutines called by the ascent loop. The upper
registers, including the stack pointer, survive each call. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

def makeTwo (i j : Fin 40) : Code real 40 :=
  .seq (.op (.copy 3 i)) (.seq (.op (.copy 4 j)) (call pair))

def makeThree (i j k : Fin 40) : Code real 40 :=
  .seq (.op (.copy 3 i)) <| .seq (.op (.copy 4 j)) <| .seq (.op (.copy 5 k)) (call triple)

theorem sameRegs (ok : Ready w b a g s) (mem : t.mem = s.mem)
    (fixed : ∀ i : Fin 40, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 → t.regs i = s.regs i) :
    Ready w b a g t := (below_limit (xs := []) ok fixed (fun j _ => congrFun mem j)).1

theorem startCall (ok : Ready w b a g s) (i : Fin 40) (free : 3 ≤ i.val)
    (ne : i ≠ 12 ∧ i ≠ 20 ∧ i ≠ 22) (v : ℕ) : Ready w b a g (s.set i (.inl v)) :=
  sameRegs ok rfl (fun j hj => by simp [Data.set,show j ≠ i by omega])

theorem input_frame (out : Made w b a g f (view t) (view u) x)
    (mem : t.mem = s.mem) : Made w b a g f (view s) (view u) x :=
  ⟨out.bank,⟨out.edits.guide,
    fun n hn k hk j lo hi => (out.edits.cells n hn k hk j lo hi).trans (congrFun mem j),
    fun j hj => (out.edits.rest j hj).trans (congrFun mem j)⟩,
    out.present,out.root,out.ptr⟩

variable [DecidableEq α] {i j k : Fin 40}

theorem makeTwo_spec (ok : Ready w b a g s) (ht : h < b)
    (left : s.regs i = .inl (address a x)) (right : s.regs j = .inl (address a y))
    (hj : 24 ≤ j.val) (l : Holds a g s x) (r : Holds a g s y)
    (nd : (x.keys++y.keys).Nodup) (len : (x.items++y.items).length < 2^b) :
    ∃ t f, Exec w (makeTwo i j) s t 101 ∧ Made w b a g f (view s) (view t) (Tree.two x y) ∧
      preserved s t := by
  let d := (s.set 3 (.inl (address a x))).set 4 (.inl (address a y))
  have rd : Ready w b a g d := startCall (startCall ok 3 (by decide) (by decide) _)
    4 (by decide) (by decide) _
  obtain ⟨v,f,run,out⟩ := pair_spec rd rfl rfl (l.frame rfl) (r.frame rfl) nd len
  obtain ⟨t,e,eq,keep⟩ := invoke run
  subst v
  refine ⟨t,f,thenDo 100 (exec_copy left (address_fit ok.arena ht x).2) <|
    thenDo 99 (exec_copy (n := address a y)
      (by simp [Data.set,show j ≠ 3 by omega,right]) (address_fit ok.arena ht y).2) e,
    input_frame out rfl,?_⟩
  intro n hn
  rw [keep n hn]
  simp [d,Data.set,show n ≠ 3 by omega,show n ≠ 4 by omega]

theorem makeThree_spec (ok : Ready w b a g s) (ht : h < b)
    (left : s.regs i = .inl (address a x)) (mid : s.regs j = .inl (address a y))
    (right : s.regs k = .inl (address a z)) (hj : 24 ≤ j.val) (hk : 24 ≤ k.val)
    (l : Holds a g s x) (m : Holds a g s y) (r : Holds a g s z)
    (nd : (x.keys++(y.keys++z.keys)).Nodup) (len : (x.items++(y.items++z.items)).length < 2^b) :
    ∃ t f, Exec w (makeThree i j k) s t 134 ∧
      Made w b a g f (view s) (view t) (Tree.three x y z) ∧ preserved s t := by
  let d := ((s.set 3 (.inl (address a x))).set 4 (.inl (address a y))).set 5 (.inl (address a z))
  have rd : Ready w b a g d := startCall (startCall (startCall ok 3 (by decide) (by decide) _)
    4 (by decide) (by decide) _) 5 (by decide) (by decide) _
  obtain ⟨v,f,run,out⟩ := triple_spec rd rfl rfl rfl (l.frame rfl) (m.frame rfl) (r.frame rfl) nd len
  obtain ⟨t,e,eq,keep⟩ := invoke run
  subst v
  refine ⟨t,f,thenDo 133 (exec_copy left (address_fit ok.arena ht x).2) <|
    thenDo 132 (exec_copy (n := address a y)
      (by simp [Data.set,show j ≠ 3 by omega,mid]) (address_fit ok.arena ht y).2) <|
    thenDo 131 (exec_copy (n := address a z)
      (by simp [Data.set,show k ≠ 3 by omega,show k ≠ 4 by omega,right])
      (address_fit ok.arena ht z).2) e,input_frame out rfl,?_⟩
  intro n hn
  rw [keep n hn]
  simp [d,Data.set,show n ≠ 3 by omega,show n ≠ 4 by omega,show n ≠ 5 by omega]

end RAMLib.Algebraic.Spine
