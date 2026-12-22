import Algorithms.Graph.FairFlow.LevelSegment

/-! Page zero holds the two terminal keys. The caller gets the
number of leaves and the next two page addresses in registers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m k w p a : ℕ} {s : Data real 11}

def pairAddresses : Code real 11 :=
  .seq (.op (.const 5 (.word 64))) <| .seq (.op (.alu .wordAdd 5 ![8,5])) <|
  .seq (.op (.alu .wordSub 10 ![2,1])) <| .seq (.op (.alu .wordSub 9 ![10,1])) <|
  .seq (.op (.alu .wordSub 2 ![9,1])) (.op (.alu .wordAdd 7 ![5,6]))

def pair : Code real 11 :=
  .seq pairAddresses <| .seq (Record.emit 5 1 [9,10]) (.op (.alu .wordAdd 5 ![7,6]))

theorem pair_spec (room : p+Segment.space a ≤ 2^w) (one : s.regs 1 = .inl 1)
    (count : s.regs 2 = .inl (n+3)) (bound : n+3 ≤ a) (pitch : s.regs 6 = .inl a)
    (data : s.regs 8 = .inl (p+88)) :
    ∃ t, Exec w pair s t 11 ∧
      OutputsSlice t.mem (Segment.page p a 0) [.inl (n+1),.inl (n+2)] ∧
      t.regs 2 = .inl n ∧ t.regs 7 = .inl (Segment.page p a 1) ∧
      t.regs 5 = .inl (Segment.page p a 2) ∧
      (∀ i, i ∈ ([0,1,3,4,6,8] : List (Fin 11)) → t.regs i = s.regs i) ∧
      ∀ j, j < p+152 ∨ p+154 ≤ j → t.mem j = s.mem j := by
  rw [Segment.space] at room
  have := Segment.fit a
  let q := p+88+64
  have small : q+2*a < 2^w := by unfold q; omega
  let d := (((((s.set 5 (.inl 64)).set 5 (.inl q)).set 10 (.inl (n+2))).set 9
    (.inl (n+1))).set 2 (.inl n)).set 7 (.inl (q+a))
  have setup : Exec w pairAddresses s d 6 := by
    unfold pairAddresses
    refine thenDo 5 (exec_word (by omega : 64 < 2^w)) <|
      thenDo 4 (exec_wordAdd (u := p+88) (v := 64) (by exact data) rfl (by omega)) <|
      thenDo 3 (exec_wordSub (i := n+3) (j := 1) (by exact count) (by exact one) (by omega) (by omega)) <|
      thenDo 2 (exec_wordSub (i := n+2) (j := 1) rfl (by exact one) (by omega) (by omega)) <|
      thenDo 1 (exec_wordSub (i := n+1) (j := 1) rfl (by exact one) (by omega) (by omega)) <|
        exec_wordAdd (u := q) (v := a) rfl (by exact pitch) (by omega)
  obtain ⟨u,go,_,out,keep,rest⟩ := Record.emit_spec (s := d) (p := q) (ptr := 5) (one := 1)
    (vs := [.inl (n+1),.inl (n+2)]) (w := w) [9,10] rfl one (by decide) (by decide)
    (by simp; omega) rfl (by simp [Record.Valid,admissible]; omega)
  have last := exec_wordAdd (dst := 5) (u := q+a) (v := a)
    (keep 7 (by decide)) ((keep 6 (by decide)).trans pitch) (by omega : q+a+a < 2^w)
  refine ⟨_,setup.seq (go.seq last),?_,keep 2 (by decide),?_,?_,?_,rest⟩
  · rw [show Segment.page p a 0 = q by norm_num [Segment.page,base,q]]
    exact out.slice
  · rw [show Segment.page p a 1 = q+a by norm_num [Segment.page,base,q,← Nat.add_assoc]]
    exact keep 7 (by decide)
  · rw [show Segment.page p a 2 = q+a+a by norm_num [Segment.page,base,q,← Nat.add_assoc,two_mul]]
    rfl
  intro i hi
  have off : i ≠ 5 := by simp at hi; omega
  simp only [Data.set,Function.update_of_ne off,keep i off]
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end GraphAlgorithms.Congestion.Network.Regional
