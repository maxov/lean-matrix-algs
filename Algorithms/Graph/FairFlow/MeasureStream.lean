import Algorithms.Graph.FairFlow.FillOwners
import Algorithms.Graph.FairFlow.HeaderCounts

/-! Recover the live arc count from the end of the interleaved
records and reuse the header arithmetic to locate the pages. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace Kernel RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w p n e k : ℕ} {s : D}
local notation "size" => rowPitch n e k

def readCounts : Block :=
  .seq (.op (.const 2 (.word 3))) <| .seq (.op (.alu .wordSub 3 ![4,19])) <|
  .seq (.op (.alu .wordDiv 3 ![3,2])) <| .seq (.op (.copy 20 3)) <|
  .seq (.op (.alu .wordAdd 2 ![21,2])) (.op (.copy 4 18))

def measureStream : Block :=
  .seq readCounts (Registers.rename (Registers.initial (by decide : 11 ≤ 24)) LevelOrder.counts)

theorem measureStream_spec (one : s.regs 1 = .inl 1) (vert : s.regs 21 = .inl n)
    (len : s.regs 18 = .inl (k+1)) (base : s.regs 19 = .inl p)
    (endAt : s.regs 4 = .inl (p+3*e)) (space : p+Segment.space size ≤ 2^w) :
    ∃ t, Exec w measureStream s t 14 ∧ t.regs 6 = .inl size ∧ t.regs 20 = .inl e ∧
      t.mem = s.mem := by
  have fit := Segment.fit size
  rw [Segment.space] at space
  obtain ⟨raw,_,edge⟩ := pitch_bounds n e k
  have v := Nat.le_mul_of_pos_left (n+3) (by omega : 0 < k+1)
  have levels := Nat.le_mul_of_pos_right (k+1) (by omega : 0 < n+3)
  let d := (((((s.set 2 (.inl 3)).set 3 (.inl (p+3*e-p))).set 3
    (.inl ((p+3*e-p)/3))).set 20 (.inl ((p+3*e-p)/3))).set 2 (.inl (n+3))).set 4 (.inl (k+1))
  have init : Exec w readCounts s d 6 := by
    unfold readCounts
    exact thenDo 5 (exec_word (by omega : 3 < 2^w)) <|
      thenDo 4 (exec_wordSub (i := p+3*e) (j := p) (by exact endAt) (by exact base)
        (by omega) (by omega)) <|
      thenDo 3 (exec_wordDiv (i := p+3*e-p) (j := 3) rfl rfl (by omega) (by omega) (by decide)) <|
      thenDo 2 (exec_copy (n := (p+3*e-p)/3) rfl (by omega)) <|
      thenDo 1 (exec_wordAdd (u := n) (v := 3) (by exact vert) rfl (by omega))
        (exec_copy (n := k+1) (by exact len) (by omega))
  have count : (p+3*e-p)/3 = e := by omega
  have input : LevelOrder.Counts (view (Registers.initial (by decide : 11 ≤ 24)) d) (n+3) e (k+1) :=
    ⟨one,rfl,congrArg Sum.inl count,rfl⟩
  obtain ⟨t,go,_,params,fr⟩ := LevelOrder.counts_spec (w := w) input (by omega) (by omega)
    (show 64+32*size < 2^w by omega)
  obtain ⟨u,run,eq,keep⟩ := Registers.invoke (by decide : 11 ≤ 24) go
  rw [← eq] at params fr
  exact ⟨u,init.seq run,params .pageSize (by intro h; cases h),
    (keep 20 (by decide)).trans (congrArg Sum.inl count),fr.mem_eq⟩

end GraphAlgorithms.Congestion.Network.Regional
