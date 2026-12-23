import Algorithms.Matrix.Order.Theory.Argmin
import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Vector.Kernel

/-! Return the index of the first minimum, with left-biased comparisons on equal keys. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
noncomputable section
variable {n w p q : ℕ} {s : D} {x : Vec n}

def chooseIndex : Block := .seq (loadAt 9 10 4 3) <|
  .seq (winner 8 11 8 11 3 9) (.op (.alu .wordAdd 3 ![3,1]))

def argmin : Block :=
  .seq (.op (.load 11 4)) <| .seq (.op (.const 8 (.word 0))) <|
    .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 2) chooseIndex)

theorem argmin_pair_spec (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (data : Holds s p x) (pos : 0 < n) :
    ∃ t, Exec w argmin s t (9*n+5) ∧ t.regs 8 = .inl (Order.firstMin x pos).val ∧
      t.regs 11 = .inr (x (Order.firstMin x pos)) := by
  let z : Fin n := ⟨0,pos⟩
  let best i := ((Order.entries x).take i).foldl lower (z,x z)
  let I (i : ℕ) (d : D) := d.regs 1 = .inl 1 ∧ d.regs 2 = .inl n ∧ d.regs 3 = .inl i ∧
    d.regs 4 = .inl p ∧ Holds d p x ∧ d.regs 8 = .inl (best i).1.val ∧ d.regs 11 = .inr (best i).2
  have start : I 0 (((s.set 11 (.inr (x z))).set 8 (.inl 0)).set 3 (.inl 0)) :=
    ⟨head.one,head.len,rfl,base,data,by simp [best,z,Data.set],by simp [best,Data.set]⟩
  have step (i : ℕ) (d : D) (h : I i d) (hi : i < n) :
      ∃ e, Exec w chooseIndex d e 7 ∧ I (i+1) e := by
    obtain ⟨one,len,idx,src,keys,key,acc⟩ := h
    let j : Fin n := ⟨i,hi⟩
    have read := exec_loadFieldAt (dst := 9) (tmp := 10) src idx (by omega : p+i < 2^w) (keys j)
    let a := (d.set 10 (.inl (p+i))).set 9 (.inr (x j))
    have choose := winner_spec (s := a) (k := 8) (v := 11) (a := 8) (b := 11) (c := 3) (d := 9)
      (x := ((best i).1.val,(best i).2)) (y := (i,x j)) key acc idx rfl
      (by decide) (by decide) ((best i).1.isLt.trans fit) (hi.trans fit)
    have next : best (i+1) = lower (best i) (j,x j) := by
      have le : i < (Order.entries x).length := by simpa [Order.entries] using hi
      unfold best
      rw [List.take_succ_eq_append_getElem le,List.foldl_append]
      simp [Order.entries,j]
    have eq : lower ((best i).1.val,(best i).2) (i,x j) =
        ((best (i+1)).1.val,(best (i+1)).2) := by
      rw [next]; simp only [lower]; split <;> rfl
    rw [eq] at choose
    let b := selected a 8 11 ((best (i+1)).1.val,(best (i+1)).2)
    have inc := exec_wordAdd (x := b) (a := 3) (b := 1) (dst := 3) (u := i) (v := 1)
      idx one (by omega : i+1 < 2^w)
    exact ⟨_,read.seq (choose.seq inc),one,len,rfl,src,keys,rfl,rfl⟩
  obtain ⟨t,loop,_,_,_,_,_,key,value⟩ := scanExact 3 2 fit I
    (fun _ _ h => ⟨h.2.2.1,h.2.1⟩) start step
  have load := exec_read (dst := 11) base (data z) (by omega : p < 2^w) rfl
  rw [show 9*n+5 = 1+(1+(1+(n*(7+2)+2))) by omega]
  refine ⟨t,load.seq ((exec_word (Nat.two_pow_pos w)).seq
    ((exec_word (Nat.two_pow_pos w)).seq loop)),?_⟩
  unfold best at key value
  rw [List.take_of_length_le (by simp [Order.entries] : (Order.entries x).length ≤ n)] at key value
  rw [← Order.firstMin_value x pos]
  exact ⟨key,value⟩

theorem argmin_spec (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (data : Holds s p x) (pos : 0 < n) :
    ∃ t, Exec w argmin s t (9*n+5) ∧ t.regs 8 = .inl (Order.firstMin x pos).val := by
  obtain ⟨t,run,key,_⟩ := argmin_pair_spec head base fit room data pos
  exact ⟨t,run,key⟩

end
end MatrixAlgorithms.Kernel
