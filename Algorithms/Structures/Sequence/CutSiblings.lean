module
public import Algorithms.Structures.Sequence.CutParts

/-! When the chosen child is at an end of a ternary branch, form
one binary subtree from the two remaining children. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def groupPair (n j k : Fin 40) : Code real 40 :=
  .seq (.op (.copy 35 n)) <| .seq (.op (.copy 36 k)) (makeTwo j 36)

structure Grouped (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State)
    (x y z : Tree α h) : Prop where
  made : Made w b a g f (view s) (view t) (Tree.two y z)
  focus : Holds a f t x
  atX : t.regs 35 = .inl (address a x)
  keep : ∀ n, fixed n ∨ n = 34 → t.regs n = s.regs n

variable [DecidableEq α] {n u v : Fin 40}

theorem groupPair_spec (ok : Ready w b a g s) (ht : h < b)
    (hx : Holds a g s x) (hy : Holds a g s y) (hz : Holds a g s z)
    (ids : u.val < 6 ∧ v.val < 6) (xp : s.regs n = .inl (address a x))
    (yp : s.regs u = .inl (address a y)) (zp : s.regs v = .inl (address a z))
    (apart : x.keys.Disjoint (y.keys++z.keys)) (nd : (y.keys++z.keys).Nodup)
    (len : (y.items++z.items).length < 2^b) :
    ∃ t f, Exec w (groupPair n u v) s t 103 ∧ Grouped w b a g f s t x y z := by
  let d := (s.set 35 (.inl (address a x))).set 36 (.inl (address a z))
  have ready : Ready w b a g d :=
    startCall (startCall ok 35 (by decide) (by decide) _) 36 (by decide) (by decide) _
  have ptr : d.regs u = .inl (address a y) := by
    simp [d,Data.set,show u ≠ 35 by omega,show u ≠ 36 by omega,yp]
  obtain ⟨t,f,e,made,regs⟩ := makeTwo_spec (j := 36) ready ht ptr rfl (by decide)
    (hy.frame rfl) (hz.frame rfl) nd len
  have out := input_frame (s := s) made rfl
  refine ⟨t,f,thenDo 102 (exec_copy xp (address_fit ok.arena ht x).2) <|
    thenDo 101 (exec_copy (n := address a z) (by simp [Data.set,show v ≠ 35 by omega,zp])
      (address_fit ok.arena ht z).2) e,⟨out,out.edits.keep hx ht (by rwa [Guide.keys_two]),
      regs 35 (by decide),?_⟩⟩
  intro j hj
  unfold fixed at hj
  rw [regs j (by omega)]
  simp [d,Data.set,show j ≠ 35 by omega,show j ≠ 36 by omega]

def groupRight : Code real 40 := .seq (groupPair 3 4 5) (select 0 15 35)
def groupLeft : Code real 40 := .seq (groupPair 5 3 4) (select 15 0 35)

theorem groupRight_spec (ok : Ready w b a g s) (ht : h < b)
    (hx : Holds a g s x) (hy : Holds a g s y) (hz : Holds a g s z)
    (xp : s.regs 3 = .inl (address a x)) (yp : s.regs 4 = .inl (address a y))
    (zp : s.regs 5 = .inl (address a z)) (pos : s.regs 34 = .inl i)
    (nd : (x.keys++(y.keys++z.keys)).Nodup) (len : (y.items++z.items).length < 2^b) :
    ∃ t f, Exec w groupRight s t 106 ∧
      Selected w b a g f s t ⟨.empty,x,.pack (.two y z),i⟩ := by
  have split := List.nodup_append.mp nd
  obtain ⟨t,f,e,d⟩ := groupPair_spec ok ht hx hy hz (by decide) xp yp zp
    (fun _ h k => split.2.2 _ h _ k rfl) split.2.1 len
  have size : Sized b (.pack (.two y z)) := by
    simpa only [Sized,Rope.keys,List.length_map,Rope.items_pack,Tree.two_items] using len
  obtain ⟨v,run,out⟩ := select_spec (j := 0) (k := 15) (n := 35)
    (l := .empty) (r := .pack (.two y z)) d.made.bank d.focus ht trivial d.made.present
    (Nat.two_pow_pos _) size (by decide) d.made.bank.init.setup.zero d.made.ptr d.atX
    ((d.keep 34 (.inr rfl)).trans pos)
  refine ⟨v,f,e.seq run,out.prepend (d.made.edits.mono ?_) (fun j hj => d.keep j (.inl hj))⟩
  simp [Partition.keys]

theorem groupLeft_spec (ok : Ready w b a g s) (ht : h < b)
    (hx : Holds a g s x) (hy : Holds a g s y) (hz : Holds a g s z)
    (xp : s.regs 3 = .inl (address a x)) (yp : s.regs 4 = .inl (address a y))
    (zp : s.regs 5 = .inl (address a z)) (pos : s.regs 34 = .inl i)
    (nd : (x.keys++(y.keys++z.keys)).Nodup) (len : (x.items++y.items).length < 2^b) :
    ∃ t f, Exec w groupLeft s t 106 ∧
      Selected w b a g f s t ⟨.pack (.two x y),z,.empty,i⟩ := by
  rw [← List.append_assoc,List.nodup_append] at nd
  obtain ⟨t,f,e,d⟩ := groupPair_spec ok ht hz hx hy (by decide) zp xp yp
    (fun _ h k => nd.2.2 _ k _ h rfl) nd.1 len
  have size : Sized b (.pack (.two x y)) := by
    simpa only [Sized,Rope.keys,List.length_map,Rope.items_pack,Tree.two_items] using len
  obtain ⟨v,run,out⟩ := select_spec (j := 15) (k := 0) (n := 35)
    (l := .pack (.two x y)) (r := .empty) d.made.bank d.focus ht d.made.present trivial
    size (Nat.two_pow_pos _) (by decide) d.made.ptr d.made.bank.init.setup.zero d.atX
    ((d.keep 34 (.inr rfl)).trans pos)
  refine ⟨v,f,e.seq run,out.prepend (d.made.edits.mono ?_) (fun j hj => d.keep j (.inl hj))⟩
  simp [Partition.keys]

end RAMLib.Algebraic.PathCut
