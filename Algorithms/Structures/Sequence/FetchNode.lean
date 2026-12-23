module
public import Algorithms.Structures.Sequence.CommitNode

/-! Read the three cached fields from a node given its parent-table
address. Only the count and minimum are needed for a join. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α}

def fetch (i j k : Fin 24) : Code real 24 :=
  .seq (locateSlot i) (Record.read 21 1 [k,19,j])

structure Fetched (a : Layout α) (s t : Machine) (x : Tree α h) (i j k : Fin 24) : Prop where
  child : Child a t x i j k
  regs : ∀ n, n.val ≤ 12 ∨ n = 20 ∨ n = 22 → n ≠ j → n ≠ k → t.regs n = s.regs n
  mem : t.mem = s.mem

theorem fetch_spec (ar : Arena w b a) (base : s.regs 20 = .inl a.start) (one : s.regs 1 = .inl 1)
    (ok : Lives a s x) (len : x.items.length < 2^b) {i j k : Fin 24}
    (ptr : s.regs i = .inl (a.addr h x.key))
    (ids : i.val < 6 ∧ 6 ≤ j.val ∧ j.val < 9 ∧ 9 ≤ k.val ∧ k.val < 12) :
    ∃ t, Exec w (fetch i j k) s t 9 ∧ Fetched a s t x i j k := by
  have ht := Rope.height_lt x len
  obtain ⟨u,run,atP,same,mem⟩ := locateSlot_spec ar ht ptr base
  have space := (ar.bound _ ht x.key).trans ar.start
  obtain ⟨d,_,win,lazy,count,_⟩ := ok.1
  have cells : Record.Packed u (slot a h x.key)
      [.inr x.best.2,.inr d,.inl x.count] :=
    ⟨(congrFun mem _).trans win,(congrFun mem _).trans lazy,(congrFun mem _).trans count,trivial⟩
  have fit : x.count < 2^w := by
    rw [← x.length]
    exact len.trans_le (Nat.pow_le_pow_right (by decide) ar.wide)
  obtain ⟨t,read,_,regs,keep,eq⟩ := Record.read_spec (w := w) [k,19,j] atP
    ((same 1 (by decide) (by decide)).trans one) (by decide) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) rfl cells
    (by simp [Record.Valid,admissible,fit])
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at regs
  have fixed (n : Fin 24) (hn : n.val ≤ 12 ∨ n = 20 ∨ n = 22) (nj : n ≠ j) (nk : n ≠ k) :
      t.regs n = s.regs n :=
    (keep n (by omega) (by simp [nk,nj]; omega)).trans (same n (by omega) (by omega))
  exact ⟨t,run.seq read,⟨⟨(fixed i (by omega) (by omega) (by omega)).trans ptr,
    regs.2.2.1,regs.1⟩,fixed,eq.trans mem⟩⟩

theorem Present.frame (ok : Present a g s x) (mem : t.mem = s.mem) : Present a g t x :=
  ⟨ok.lives.frame (fun _ _ _ _ j _ _ => congrFun mem j),ok.inner⟩

theorem Start.frame (init : Start w b a g s) (mem : t.mem = s.mem)
    (regs : ∀ n, n.val ≤ 5 ∨ n = 12 ∨ n = 22 → t.regs n = s.regs n) :
    Start w b a g t :=
  ⟨init.space,⟨(regs 0 (by decide)).trans init.setup.zero,
    (regs 1 (by decide)).trans init.setup.one,(regs 2 (by decide)).trans init.setup.step,
    (regs 12 (by decide)).trans init.setup.pos⟩,(regs 22 (by decide)).trans init.base,
    init.table.frame mem⟩

theorem Child.frame {i j k : Fin 24} (c : Child a s x i j k)
    (pi : t.regs i = s.regs i) (pj : t.regs j = s.regs j) (pk : t.regs k = s.regs k) :
    Child a t x i j k :=
  ⟨pi.trans c.ptr,pj.trans c.size,pk.trans c.val⟩

theorem Committed.frame_input [DecidableEq α] {u : Machine} {us : Log α}
    (out : Committed w b a g t u x us) (mem : t.mem = s.mem) : Committed w b a g s u x us :=
  ⟨out.table,out.index,out.lives,out.result,out.base,fun j hj lo => (out.frame j hj lo).trans (congrFun mem j)⟩

end RAMLib.Algebraic.PathNode
