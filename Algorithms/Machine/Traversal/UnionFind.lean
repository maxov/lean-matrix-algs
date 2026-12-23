module
public import Algorithms.Foundations.Sequence.DisjointSets
public import Algorithms.Machine.Algebraic.Tabulate
public import Algorithms.Machine.Algebraic.Equality
public import Algorithms.Machine.Memory.Scratch

/-! A disjoint-set forest in one word per element. Entries below n are
parent indices. Root entries encode n plus the size of the component.
Registers 17 and 18 hold the length and base throughout. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.UnionFind
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {w n p : ℕ} {s t : Data real 24} {d : DisjointSets n} {v z : Fin 24}

def cell (d : DisjointSets n) (i : Fin n) : ℕ :=
  if d.rep i = i then n+d.mass i else (d.parent i).val

structure Table (d : DisjointSets n) (p w : ℕ) (s : Data real 24) : Prop where
  len : s.regs 17 = .inl n
  base : s.regs 18 = .inl p
  wide : 2*n < 2^w
  room : p+n ≤ 2^w
  data : ∀ i : Fin n, s.mem (p+i.val) = .inl (cell d i)

theorem Table.keep (h : Table d p w s) (len : t.regs 17 = s.regs 17)
    (base : t.regs 18 = s.regs 18) (mem : t.mem = s.mem) : Table d p w t :=
  ⟨len.trans h.len,base.trans h.base,h.wide,h.room,fun i => (congrFun mem _).trans (h.data i)⟩

theorem Table.fit (h : Table d p w s) (i : Fin n) : cell d i < 2^w := by
  have := h.wide
  have := d.bound i
  unfold cell
  split <;> omega

def initSlots : Tabulate 24 := ⟨3,17,1,18,10,8,by decide,by decide⟩

def init : Code real 24 :=
  initSlots.program (.op (.alu .wordAdd 10 ![17,1]))

theorem init_spec (len : s.regs 17 = .inl n) (base : s.regs 18 = .inl p)
    (one : s.regs 1 = .inl 1) (wide : 2*n < 2^w) (room : p+n ≤ 2^w) :
    ∃ t, Exec w init s t (1+(n*6+2)) ∧ Table (DisjointSets.singletons n) p w t ∧
      ∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a := by
  let P (j : Fin 24) := j ≠ 3 ∧ j ≠ 8 ∧ j ≠ 10
  obtain ⟨t,run,_,data,keep,rest⟩ := initSlots.spec P (s := s)
    (z := fun _ : Fin n => .inl (n+1)) (b := 1)
    (element := .op (.alu .wordAdd 10 ![17,1]))
    (by unfold P; decide) (by unfold P; decide)
    (fun i => decide_eq_true (by have := i.isLt; omega : n+1 < 2^w))
    one len base (by omega) room rfl (by
      intro j d h
      have := j.isLt
      have add := exec_wordAdd (dst := 10) ((h.keep 17 (by unfold P; decide)).trans len)
        ((h.keep 1 (by unfold P; decide)).trans one) (by omega : n+1 < 2^w)
      exact ⟨_,add,rfl,h.idx,fun i hi => Function.update_of_ne hi.2.2 _ _,rfl⟩)
  refine ⟨t,run,⟨(keep 17 (by unfold P; decide)).trans len,(keep 18 (by unfold P; decide)).trans base,
    wide,room,?_⟩,rest⟩
  intro i
  simpa [cell,DisjointSets.singletons] using data i

def follow (v z : Fin 24) : Code real 24 :=
  .loop (belowLength z 17) (.seq (.op (.copy v z)) (loadAt z 8 18 v))

def find (v z : Fin 24) : Code real 24 :=
  .seq (loadAt z 8 18 v) (follow v z)

def findTime (n : ℕ) := 4 + Nat.log 2 n * 5

def Slots (v z : Fin 24) :=
  v ≠ z ∧ v ≠ 8 ∧ v ≠ 17 ∧ v ≠ 18 ∧ z ≠ 17 ∧ z ≠ 18

private theorem follow_spec (ok : Slots v z) (i : Fin n) (h : Table d p w s)
    (cur : s.regs v = .inl i.val) (key : s.regs z = .inl (cell d i))
    (fuel : ℕ) (depth : d.remaining i ≤ fuel) :
    ∃ t, ExecWithin w (follow v z) s t (fuel*5+2) ∧
      t.regs v = .inl (d.rep i).val ∧ t.regs z = .inl (n+d.mass (d.rep i)) := by
  induction fuel using Nat.strong_induction_on generalizing s i with
  | ind fuel ih =>
    obtain ⟨vz,v8,v17,v18,z17,z18⟩ := ok
    have wide := h.wide
    have space := h.room
    have test := wordLt_eval (h.fit i) (by omega : n < 2^w) key h.len
    by_cases root : d.rep i = i
    · have no : (belowLength z 17).eval w s = some false := by
        simpa [cell,root] using test
      exact ⟨s,(show ExecWithin w (follow v z) s s 2 from .loop_exit no).mono (by omega),
        by rw [root]; exact cur, by simpa [cell,root] using key⟩
    have lt := (d.parent i).isLt
    have yes : (belowLength z 17).eval w s = some true := by simpa [cell,root,lt] using test
    rw [cell,ite_eq_right root] at key
    have move := exec_copy (dst := v) key (by omega : (d.parent i).val < 2^w)
    let a := s.set v (.inl (d.parent i).val)
    have read := exec_loadWordAt (s := a) (dst := z) (tmp := 8) (base := 18) (index := v)
      (by simpa [a,Data.set,Ne.symm v18] using h.base) (by simp [a,Data.set])
      (by omega : p+(d.parent i).val < 2^w) (h.fit _) (h.data (d.parent i))
    let b := (a.set 8 (.inl (p+(d.parent i).val))).set z (.inl (cell d (d.parent i)))
    have next : Table d p w b := h.keep
      (by simp [b,a,Data.set,Ne.symm z17,Ne.symm v17])
      (by simp [b,a,Data.set,Ne.symm z18,Ne.symm v18]) rfl
    have dec := d.decrease i root
    obtain ⟨t,run,r,k⟩ := ih (fuel-1) (by omega) (d.parent i) next
      (by simp [b,a,Data.set,vz,v8]) (by simp [b,Data.set]) (by omega)
    rw [d.up] at r k
    have iter := Cslib.Program.ExecWithin.loop_iter yes (move.within.seq read.within) run
    exact ⟨t,iter.mono (by omega),r,k⟩

theorem find_spec (ok : Slots v z) (i : Fin n) (h : Table d p w s)
    (cur : s.regs v = .inl i.val) :
    ∃ t, ExecWithin w (find v z) s t (findTime n) ∧
      t.regs v = .inl (d.rep i).val ∧ t.regs z = .inl (n+d.mass (d.rep i)) ∧
      Frame {v,z,8} ∅ s t := by
  obtain ⟨vz,v8,v17,v18,z17,z18⟩ := ok
  have := h.room
  have read := exec_loadWordAt (dst := z) (tmp := 8) h.base cur (by omega : p+i.val < 2^w)
    (h.fit _) (h.data i)
  let a := (s.set 8 (.inl (p+i.val))).set z (.inl (cell d i))
  have next : Table d p w a := h.keep (by simp [a,Data.set,Ne.symm z17])
    (by simp [a,Data.set,Ne.symm z18]) rfl
  obtain ⟨t,run,r,k⟩ := follow_spec (v := v) (z := z) ⟨vz,v8,v17,v18,z17,z18⟩
    i next (by simpa [a,Data.set,vz,v8] using cur) (by simp [a,Data.set]) (Nat.log 2 n)
    (Nat.sub_le ..)
  have all : ExecWithin w (find v z) s t (findTime n) :=
    (read.within.seq run).mono (by unfold findTime; omega)
  refine ⟨t,all,r,k,?_⟩
  apply Frame.scratch all
  simp [find,follow,loadAt,Cslib.Program.Code.ops,Frame.destination]

end RAMLib.Algebraic.UnionFind
