module
public import Algorithms.Structures.Sequence.PathMemory

/-! Add to a path's cached minimum and pending tag in place.
The same code works for a leaf. All descendants retain their cells. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

def locateSlot (i : Fin 24) : Code real 24 :=
  .seq (.op (.alu .wordSub 21 ![i,20])) <|
  .seq (.op (.alu .wordAdd 23 ![21,21])) (.op (.alu .wordAdd 21 ![23,21]))

theorem locateSlot_spec (ar : Arena w b a) (level : h < b) {k : α} {i : Fin 24}
    (ptr : s.regs i = .inl (a.addr h k)) (base : s.regs 20 = .inl a.start) :
    ∃ t, Exec w (locateSlot i) s t 3 ∧ t.regs 21 = .inl (slot a h k) ∧
      (∀ j, j ≠ 21 → j ≠ 23 → t.regs j = s.regs j) ∧ t.mem = s.mem := by
  have bound := ar.bound h level k
  have high := ar.start
  have size := Nat.lt_of_succ_lt (a.range (room_of_space ar.toSpace) h level k).2
  let d := a.addr h k - a.start
  have eq : slot a h k = d+d+d := by unfold slot d; omega
  refine ⟨_,thenDo 2 (exec_wordSub ptr base size (Nat.le_add_right _ _)) <|
    thenDo 1 (exec_wordAdd (u := d) (v := d) rfl rfl (by omega)) <|
    exec_wordAdd (u := d+d) (v := d) rfl rfl (by omega),by rw [eq]; rfl,?_,rfl⟩
  intro j hj hj'
  simp [Data.set,hj,hj']

def update : Code real 24 :=
  .seq (.op (.load 13 21)) <|
  .seq (.op (.alu .add 13 ![13,14])) (.op (.store 21 13))

theorem update_spec {u v : ℝ} (ptr : s.regs 21 = .inl p) (fit : p < 2^w)
    (cell : s.mem p = .inr u) (delta : s.regs 14 = .inr v) :
    Exec w update s ((s.set 13 (.inr u) |>.set 13 (.inr (u+v))).write p (.inr (u+v))) 3 := by
  have load := exec_read (dst := 13) ptr cell fit rfl
  have add := exec_add (s := s.set 13 (.inr u)) (dst := 13) (a := 13) (b := 14)
    (x := u) (y := v) (w := w) rfl delta
  let d := (s.set 13 (.inr u)).set 13 (.inr (u+v))
  have atP : d.regs 21 = .inl p := ptr
  have val : d.regs 13 = .inr (u+v) := rfl
  have wr := Exec.store (k := w) (x := d) (addr := 21) (src := 13) (a := p)
    (by simp [real,model,address,atP,fit]) (by simp [real,model,admissible,val])
  exact load.seq (add.seq wr)

def shift : Code real 24 :=
  .seq (locateSlot 15) <|
  .seq update <| .seq (.op (.alu .wordAdd 21 ![21,1])) update

theorem updatePair {u v d : ℝ} (ptr : s.regs 21 = .inl p) (one : s.regs 1 = .inl 1)
    (fit : p+1 < 2^w) (first : s.mem p = .inr u) (second : s.mem (p+1) = .inr v)
    (delta : s.regs 14 = .inr d) :
    ∃ t, Exec w (.seq update (.seq (.op (.alu .wordAdd 21 ![21,1])) update)) s t 7 ∧
      t.mem p = .inr (u+d) ∧ t.mem (p+1) = .inr (v+d) ∧
      (∀ j, j ≠ 13 → j ≠ 21 → t.regs j = s.regs j) ∧
      ∀ j, j < p ∨ p+2 ≤ j → t.mem j = s.mem j := by
  refine ⟨_,thenDo 4 (update_spec ptr (by omega) first delta) <|
    thenDo 3 (exec_wordAdd (u := p) (v := 1) (by exact ptr) (by exact one) fit) <|
    update_spec (p := p+1) (u := v) (v := d) rfl fit
      (by simp [Data.set,Data.write,second]) (by exact delta),?_,?_,?_,?_⟩
  · simp [Data.write,Data.set]
  · simp [Data.write]
  · intro j hj h
    simp [Data.write,Data.set,hj,h]
  · intro j hj
    simp [Data.write,Data.set,show j ≠ p by omega,show j ≠ p+1 by omega]


theorem shift_cache (r : Raw α h) (u d : ℝ) (ht : tag u r) :
    tag (u+d) (r.shift d) ∧ (r.shift d).best.1 = r.best.1 ∧
    cells a (r.shift d) (u+d) =
      .inr (r.best.2+d) :: .inr (u+d) :: .inl r.count :: links a r := by
  cases r <;> simp [Raw.shift,Raw.best,tag,offset,cells,Raw.count,links] at ht ⊢ <;> exact ht

theorem shift_spec (ar : Arena w b a) (level : h < b) (ok : Lives a s x) {d : ℝ}
    (ptr : s.regs 15 = .inl (a.addr h x.key)) (base : s.regs 20 = .inl a.start)
    (one : s.regs 1 = .inl 1) (delta : s.regs 14 = .inr d) :
    ∃ t, Exec w shift s t 10 ∧ Lives a t (x.shift d) ∧
      (∀ j, j ≠ 13 → j ≠ 21 → j ≠ 23 → t.regs j = s.regs j) ∧
      ∀ j, j < slot a h x.key ∨ slot a h x.key + 2 ≤ j → t.mem j = s.mem j := by
  obtain ⟨v,run,atV,regs,mem⟩ := locateSlot_spec ar level ptr base
  have bound := (ar.bound _ level x.key).trans ar.start
  obtain ⟨u,ht,first,second,rest⟩ := ok.1
  obtain ⟨t,add,win,lazy,keep,frame⟩ := updatePair atV
    ((regs 1 (by decide) (by decide)).trans one) (by omega : slot a h x.key+1 < 2^w)
    ((congrFun mem _).trans first) ((congrFun mem _).trans second)
    ((regs 14 (by decide) (by decide)).trans delta)
  have same (j) (hj : j < slot a h x.key ∨ slot a h x.key + 2 ≤ j) : t.mem j = s.mem j :=
    (frame j hj).trans (congrFun mem _)
  refine ⟨t,run.seq add,⟨?_,?_⟩,fun j hj ne hs => (keep j hj ne).trans (regs j ne hs),same⟩
  · obtain ⟨tagged,key,eq⟩ := shift_cache (a := a) x.val u d ht
    refine ⟨u+d,tagged,?_⟩
    change Record.Packed t (slot a h (x.val.shift d).best.1) (cells a (x.val.shift d) (u+d))
    rw [eq,key]
    exact ⟨win,lazy,Record.Packed.frame rest (fun j h _ => same j (.inr h))⟩
  · have inside := descendants_frame (t := t) ok.2 (by
      intro n hn k _ j lo hi
      have := slots (a := a) (n := n) (m := h) (i := k) (j := x.key) (.inl hn.ne)
      exact same j (by omega))
    obtain ⟨x,valid⟩ := x
    cases x <;> exact inside

end RAMLib.Algebraic.PathNode
