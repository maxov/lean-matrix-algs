import Algorithms.Graph.FairFlow.MeasureStream
import Algorithms.Graph.FairFlow.ArcRecords

/-! Locate the scratch, owner and graph pages using one stride.
The interleaved records are still intact when the copy begins. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace Kernel RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w p n e k : ℕ} {s : D}
local notation "size" => rowPitch n e k

def pages : Block :=
  .seq (.op (.const 16 (.word 152))) <| .seq (.op (.alu .wordAdd 16 ![19,16])) <|
  .seq (.op (.alu .wordAdd 17 ![16,6])) <| .seq (.op (.alu .wordAdd 4 ![17,6])) <|
  .seq (.op (.copy 2 20)) (.op (.copy 3 19))

def arcPage : Block := .seq measureStream pages

theorem arcPage_spec (one : s.regs 1 = .inl 1) (vert : s.regs 21 = .inl n)
    (len : s.regs 18 = .inl (k+1)) (base : s.regs 19 = .inl p)
    (endAt : s.regs 4 = .inl (p+3*e)) (space : p+Segment.space size ≤ 2^w) :
    ∃ t, Exec w arcPage s t 20 ∧ Bounds t e ∧ t.regs 3 = .inl p ∧
      t.regs 4 = .inl (Segment.page p size 2) ∧ t.regs 16 = .inl (Segment.page p size 0) ∧
      t.regs 17 = .inl (Segment.page p size 1) ∧ t.regs 20 = .inl e ∧ t.mem = s.mem := by
  obtain ⟨u,run,stride,count,mem⟩ := measureStream_spec one vert len base endAt space
  have ptr := (Frame.saved run.within 19 rfl).trans base
  have unit := (Frame.saved run.within 1 rfl).trans one
  have fit := Segment.fit size
  have edge := (pitch_bounds n e k).2.2
  rw [Segment.space] at space
  have small : p+152+size+size < 2^w := by omega
  let t := (((((u.set 16 (.inl 152)).set 16 (.inl (p+152))).set 17 (.inl (p+152+size))).set 4
    (.inl (p+152+size+size))).set 2 (.inl e)).set 3 (.inl p)
  have go : Exec w pages u t 6 := by
    unfold pages
    exact thenDo 5 (exec_word (by omega : 152 < 2^w)) <|
      thenDo 4 (exec_wordAdd (u := p) (v := 152) (by exact ptr) rfl (by omega)) <|
      thenDo 3 (exec_wordAdd (u := p+152) (v := size) rfl (by exact stride) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := p+152+size) (v := size) rfl (by exact stride) small) <|
      thenDo 1 (exec_copy (n := e) (by exact count) (by omega))
        (exec_copy (n := p) (by exact ptr) (by omega))
  refine ⟨t,run.seq go,⟨unit,rfl⟩,rfl,?_,?_,?_,count,mem⟩
  all_goals norm_num [Segment.page,Workspace.base,← Nat.add_assoc,two_mul]; rfl

end GraphAlgorithms.Congestion.Network.Regional
