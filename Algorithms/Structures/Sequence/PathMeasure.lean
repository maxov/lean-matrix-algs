module
public import Algorithms.Structures.Sequence.PathStore

/-! Read a path root’s cached count and minimum and recover the winning leaf address. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathStore
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine PathCut
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}
variable {v : α} {d : ℝ} {ls rs : List (α × ℝ)}

theorem leaf_address (a : Layout α) (x : Tree α h) :
    a.start + (Spine.address a x - a.start) % (2*a.size) = a.addr 0 x.key := by
  have bound := (a.label x.key).isLt
  unfold Spine.address Layout.addr
  rw [Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_left_comm 2 h,
    Nat.mul_comm h (2*a.size),Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 2*(a.label x.key).val < 2*a.size)]
  simp

def measure (i : Fin 40) : Code real 40 :=
  .seq (.op (.copy 3 i)) <| .seq (call (fetch 3 6 9)) <|
  .seq (.op (.alu .wordSub 10 ![3,20])) <|
  .seq (.op (.alu .wordMod 10 ![10,2])) (.op (.alu .wordAdd 10 ![20,10]))

structure Measured (w b : ℕ) (a : Layout α) (g : Guide α) (s t : Spine.State)
    (x : Tree α h) : Prop where
  ready : Ready w b a g t
  ptr : t.regs 3 = .inl (Spine.address a x)
  count : t.regs 6 = .inl x.count
  value : t.regs 9 = .inr x.best.2
  key : t.regs 10 = .inl (a.addr 0 x.key)
  fixed : preserved s t
  mem : t.mem = s.mem

theorem measure_spec {i : Fin 40} (ok : Ready w b a g s) (tree : Holds a g s x)
    (len : x.items.length < 2^b) (ptr : s.regs i = .inl (Spine.address a x)) :
    ∃ t, Exec w (measure i) s t 13 ∧ Measured w b a g s t x := by
  have ht := Rope.height_lt x len
  have bound := (address_fit ok.arena ht x).2
  have cp := exec_copy (dst := 3) ptr bound
  let u := s.set 3 (.inl (Spine.address a x))
  have st : Ready w b a g u := startCall ok 3 (by decide) (by decide) _
  have lived : Holds a g u x := tree.frame rfl
  obtain ⟨v,run,out⟩ := fetch_spec st.arena st.base st.init.setup.one lived.lives len
    (i := 3) (j := 6) (k := 9) rfl (by decide)
  obtain ⟨y,e,eq,keep⟩ := invoke run
  subst v
  have ready : Ready w b a g y := st.frame out.mem
    (fun n hn => out.regs n (by omega) (by omega) (by omega))
  have addr : y.regs 3 = .inl (Spine.address a x) := out.child.ptr
  have base : y.regs 20 = .inl a.start := ready.base
  have step : y.regs 2 = .inl (2*a.size) := ready.init.setup.step
  obtain ⟨pos,fit⟩ := stride_fit ok ht x
  have hi := Nat.lt_of_succ_lt (a.range (room_of_space ok.arena.toSpace)
    0 (by omega : 0 < b) x.key).2
  let m := Spine.address a x - a.start
  have le : a.start + m % (2*a.size) < 2^w := by rw [leaf_address]; exact hi
  let t := ((y.set 10 (.inl m)).set 10 (.inl (m%(2*a.size)))).set 10
    (.inl (a.start + m%(2*a.size)))
  have stable (j : Fin 40) (hj : j ≠ 10) : t.regs j = y.regs j := by simp [t,Data.set,hj]
  refine ⟨t,thenDo 12 cp <| thenDo 3 e <|
    thenDo 2 (exec_wordSub addr base bound (Nat.le_add_right ..)) <|
    thenDo 1 (exec_wordMod (i := m) (j := 2*a.size) rfl (by exact step) (by omega) fit pos) <|
    exec_wordAdd (u := a.start) (v := m%(2*a.size)) (by exact base) rfl le,
    ⟨sameRegs ready rfl (fun j hj => stable j (by omega)),addr,out.child.size,out.child.val,
      congrArg Sum.inl (leaf_address a x),?_,out.mem⟩⟩
  intro j hj
  rw [stable j (by omega),keep j hj]
  simp [u,Data.set,show j ≠ 3 by omega]

end RAMLib.Algebraic.PathStore
