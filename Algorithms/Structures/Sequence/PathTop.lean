module
public import Algorithms.Structures.Sequence.LastLeaf

/-! A query by vertex first finds the balanced tree's root and
the vertex rank. Then a read-only descent gives the path's top vertex. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α} {k : α} {i : ℕ}

def findRoot : Code real 24 :=
  .seq (.op (.copy 3 0)) <|
  .seq (Registers.rename window walk) (.op (.copy 15 4))

def top : Code real 24 := .seq findRoot lastLeaf

theorem findRoot_spec (ok : Bank w b a g s) (len : x.items.length < 2^b)
    (index : Guide.Root g x) (loc : x.keys[i]? = some k)
    (ptr : s.regs 18 = .inl (a.addr 0 k)) :
    ∃ t, Exec w findRoot s t (7*(h+1)+4) ∧ Bank w b a g t ∧
      t.regs 15 = .inl (a.addr h x.key) ∧ t.regs 3 = .inl i ∧ t.mem = s.mem := by
  let d := s.set 3 (.inl 0)
  have init : At (Registers.view window d) (a.addr 0 k) 0 :=
    ⟨ok.init.setup.zero,ok.init.setup.one,ptr,rfl⟩
  have table : Stored w b a.addr g (Registers.view window d) := ok.init.table.frame rfl
  obtain ⟨u,e,atEnd,root,mem⟩ := locate table index len ok.arena.wide loc init
  let v := Registers.merge window d u
  have move : v.regs 4 = .inl (a.addr h x.key) := (Registers.read window d u 4).trans root
  have bound := Nat.lt_of_succ_lt (table.range h (Rope.height_lt x len) x.key).2
  have save := exec_copy (dst := 15) move bound
  have clear := exec_copy (dst := 3) ok.init.setup.zero (Nat.two_pow_pos w)
  have live : Bank w b a g v := ok.frame mem (by
    intro j hj
    by_cases low : j.val < 2
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl
      · exact (Registers.read window d u 0).trans (atEnd.zero.trans ok.init.setup.zero.symm)
      · exact (Registers.read window d u 1).trans (atEnd.one.trans ok.init.setup.one.symm)
    have same : v.regs j = d.regs j := by
      apply Registers.other
      intro n eq
      have val := congrArg Fin.val eq
      simp only [window,Function.Embedding.coeFn_mk] at val
      split at val <;> omega
    rw [same]
    simp [d,Data.set,show j ≠ 3 by omega])
  rw [show 7*(h+1)+4 = 1+(7*(h+1)+2+1) by omega]
  exact ⟨_,clear.seq ((Registers.exec window e).seq save),live.frame rfl
    (fun j hj => by simp [Data.set,show j ≠ 15 by omega]),rfl,
    (Registers.read window d u 3).trans atEnd.rank,mem⟩

theorem top_spec (ok : Bank w b a g s) (len : x.items.length < 2^b)
    (index : Guide.Root g x) (valid : Lives a s x) (mem : k ∈ x.keys)
    (ptr : s.regs 18 = .inl (a.addr 0 k)) :
    ∃ t, ExecWithin w top s t (28*b+6) ∧ Bank w b a g t ∧
      t.regs 16 = .inl (a.addr 0 x.val.last) ∧ t.mem = s.mem := by
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,run,bank,root,_,eq⟩ := findRoot_spec ok len index loc ptr
  obtain ⟨t,⟨m,le,e⟩,ready,last,same⟩ := lastLeaf_spec bank len
    (valid.frame (fun _ _ _ _ j _ _ => congrFun eq j)) root
  have ht := Rope.height_lt x len
  exact ⟨t,⟨_,by omega,run.seq e⟩,ready,last,same.trans eq⟩

end RAMLib.Algebraic.PathNode
