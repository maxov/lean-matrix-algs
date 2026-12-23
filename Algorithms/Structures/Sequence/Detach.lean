module
public import Algorithms.Structures.Sequence.PathBank

/-! A subtree separated from its parent already has the right
internal links. Clear just the link at the subtree root. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α}

def detach : Code real 24 :=
  .seq (.op (.copy 18 15)) <|
  .seq (.op (.copy 4 0)) <|
  .seq (.op (.copy 5 0)) (Registers.rename window writePair)

theorem detach_spec [DecidableEq α] (bank : Bank w b a g s) (tree : Present a g s x)
    (ht : h < b) (ptr : s.regs 15 = .inl (a.addr h x.key)) :
    ∃ t f, Exec w detach s t 7 ∧ Made w b a g f s t x := by
  let p := a.addr h x.key
  let d := ((s.set 18 (.inl p)).set 4 (.inl 0)).set 5 (.inl 0)
  let u : Write α := ⟨h,x.key,none⟩
  have prep : Inputs a u (Registers.view window d) :=
    ⟨bank.init.setup.zero,bank.init.setup.one,rfl,rfl,rfl⟩
  have table : Stored w b a.addr g (Registers.view window d) := bank.init.table.frame rfl
  obtain ⟨v,wr,out,z,o,_,_,fr⟩ := write_spec table (room_of_space bank.init.space)
    (show Fits b w u from ⟨ht,by simp [u]⟩) prep
  let t := Registers.merge window d v
  have fit := Nat.lt_of_succ_lt (table.range h ht x.key).2
  have exec : Exec w detach s t 7 :=
    thenDo 6 (exec_copy ptr fit) <|
    thenDo 5 (exec_copy (n := 0) (by exact bank.init.setup.zero) (Nat.two_pow_pos w)) <|
    thenDo 4 (exec_copy (n := 0) (by exact bank.init.setup.zero) (Nat.two_pow_pos w))
      (Registers.exec window wr)
  have keep (i : Fin 24) (hi : i = 2 ∨ i = 12 ∨ i = 15 ∨ i = 20 ∨ i = 22) :
      t.regs i = s.regs i := by
    unfold t
    rw [Registers.other]
    · simp [d,Data.set,show i ≠ 5 by omega,show i ≠ 4 by omega,show i ≠ 18 by omega]
    intro j hj
    have e := congrArg Fin.val hj
    simp only [window,Function.Embedding.coeFn_mk] at e
    split at e <;> omega
  have low : a.start ≤ p := Nat.le_add_right _ _
  have high : p+1 < limit a b := by
    have m := Nat.mul_le_mul_right a.size ht
    rw [Nat.succ_mul] at m
    have := (a.label x.key).isLt
    unfold p limit Layout.buffer Layout.addr
    omega
  have frame (j) (hj : j < a.start ∨ limit a b ≤ j) : t.mem j = s.mem j :=
    fr j (by change j ≠ p; omega) (by change j ≠ p+1; omega)
  have same (n) (hn : n < b) (k : α) : Same a s t n k := by
    intro j lo hi
    have := bank.arena.bound n hn k
    exact frame j (.inl (by omega))
  have init : Start w b a (g.put u) t := by
    refine ⟨bank.init.space,⟨(Registers.read window d v 0).trans (z.trans bank.init.setup.zero),
      (Registers.read window d v 1).trans (o.trans bank.init.setup.one),
      (keep 2 (by decide)).trans bank.init.setup.step,(keep 12 (by decide)).trans bank.init.setup.pos⟩,
      (keep 22 (by decide)).trans bank.init.base,?_⟩
    unfold t
    rw [Registers.view_merge]; exact out
  refine ⟨t,_,exec,⟨⟨init,bank.arena,(keep 20 (by decide)).trans bank.base⟩,
    ⟨?_,fun n hn k _ => same n hn k,fun j hj => frame j (.inr hj)⟩,
    ⟨tree.lives.frame (fun n hn k _ => same n (hn.trans_lt ht) k),
      tree.inner.put x.key none⟩,by simp [Guide.put,u],(keep 15 (by decide)).trans ptr⟩⟩
  intro n k no
  have ne : k ≠ x.key := by rintro rfl; exact no x.key_mem
  simp [Guide.put,u,ne]

end RAMLib.Algebraic.PathNode
