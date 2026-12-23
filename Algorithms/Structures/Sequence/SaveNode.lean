module
public import Algorithms.Structures.Sequence.PathShift

/-! Materialize a branch or leaf in its assigned slot. The three
link registers can be chosen separately so missing children use zero. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

theorem valid_cells (ar : Arena w b a) (len : x.items.length < 2^b) (d : ℝ) :
    Record.Valid w (cells a x.val d) := by
  have ht := Rope.height_lt x len
  have count : x.val.count < 2^w := by
    change x.count < 2^w
    rw [← x.length]; exact len.trans_le (Nat.pow_le_pow_right (by decide) ar.wide)
  have lower : Record.Valid w (links a x.val) := by
    have small (n) (hn : n < b) (k : α) : a.addr n k < 2^w :=
      Nat.lt_of_succ_lt (a.range (room_of_space ar.toSpace) n hn k).2
    obtain ⟨r,ok⟩ := x
    cases r with
    | leaf => simp [links,Record.Valid,admissible]
    | @two n => simp [links,Record.Valid,admissible,small n (by omega)]
    | @three n => simp [links,Record.Valid,admissible,small n (by omega)]
  intro v hv
  rcases List.mem_append.mp hv with left|right
  · simp at left
    rcases left with rfl|rfl|rfl <;> simp [admissible,count]
  exact lower v right

structure Saved (a : Layout α) (s t : Machine) (x : Tree α h) : Prop where
  lives : Lives a t x
  regs : ∀ i, i ≠ 21 → i ≠ 23 → t.regs i = s.regs i
  frame : ∀ j, j < slot a h x.key ∨ slot a h x.key+6 ≤ j → t.mem j = s.mem j

def save (i j k : Fin 24) : Code real 24 :=
  .seq (locateSlot 15) (Record.emit 21 1 [16,19,17,i,j,k])

theorem save_spec (ar : Arena w b a) (len : x.items.length < 2^b)
    (base : s.regs 20 = .inl a.start) (one : s.regs 1 = .inl 1)
    (cur : Child a s x 15 17 16) (zero : s.regs 19 = .inr 0)
    (tagged : tag 0 x.val) (kids : descendants a s x.val)
    {i j k : Fin 24} (below : i.val < 20 ∧ j.val < 20 ∧ k.val < 20)
    (ptrs : [s.regs i,s.regs j,s.regs k] = links a x.val) :
    ∃ t, Exec w (save i j k) s t 15 ∧ Saved a s t x := by
  have level := Rope.height_lt x len
  obtain ⟨u,e,atP,same,mem⟩ := locateSlot_spec ar level cur.ptr base
  have space := (ar.bound h level x.key).trans ar.start
  have view : [16,19,17,i,j,k].map u.regs = cells a x.val 0 := by
    rw [cells,← ptrs]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    rw [same 16 (by decide) (by decide),same 19 (by decide) (by decide),
      same 17 (by decide) (by decide),same i (by omega) (by omega),same j (by omega) (by omega),
      same k (by omega) (by omega),cur.val,cur.size,zero]
    rfl
  obtain ⟨t,wr,_,packed,regs,fr⟩ := Record.emit_spec [16,19,17,i,j,k] atP
    ((same 1 (by decide) (by decide)).trans one) (by decide) (by simp; omega)
    space view (valid_cells ar len 0)
  have frame (j) (hj : j < slot a h x.key ∨ slot a h x.key + 6 ≤ j) : t.mem j = s.mem j :=
    (fr j hj).trans (congrFun mem _)
  refine ⟨t,e.seq wr,⟨⟨⟨0,tagged,packed⟩,descendants_frame kids ?_⟩,
    fun i hi hj => (regs i hi).trans (same i hi hj),frame⟩⟩
  intro n hn k _ j lo hi
  have := slots (a := a) (n := n) (m := h) (i := k) (j := x.key) (.inl hn.ne)
  exact frame j (by omega)

end RAMLib.Algebraic.PathNode
