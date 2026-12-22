import Algorithms.Graph.FairFlow.SelectTrim
import Algorithms.Matrix.Workspace.LocatePage

/-! Recover two regional pointers and the parent length
from the three words immediately before the solver workspace. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
open Workspace

def readResume : Block :=
  .seq (.op (.const 10 (.word 3))) <| .seq (.op (.alu .wordSub 10 ![19,10]))
    (Algebraic.Record.read 10 1 [22,2,3])

theorem readResume_spec (one : s.regs 1 = .inl 1) (ptr : s.regs 19 = .inl (p+3))
    (data : OutputsSlice s.mem p (resumeCells z n d))
    (low : d+n ≤ z) (hi : z ≤ p) (room : p+3 < 2^w) :
    ∃ t, Exec w readResume s t 8 ∧ t.mem = s.mem ∧
      t.regs 22 = .inl z ∧ t.regs 2 = .inl n ∧ t.regs 3 = .inl d := by
  have lit := exec_word (s := s) (w := w) (dst := 10) (n := 3) (by omega)
  let u := s.set 10 (.inl 3)
  have sub := exec_wordSub (s := u) (a := 19) (b := 10) (dst := 10)
    (i := p+3) (j := 3) ptr rfl room (by omega)
  rw [Nat.add_sub_cancel] at sub
  let v := u.set 10 (.inl p)
  obtain ⟨t,go,_,vals,_,fr⟩ := Algebraic.Record.read_spec (s := v) (p := p) (ptr := 10)
    (one := 1) (w := w) [22,2,3] rfl one (by decide) (by decide) (by decide) (by decide)
    room (vs := resumeCells z n d) rfl (by
      obtain ⟨a,tail⟩ := outputsSlice_cons.mp data
      obtain ⟨b,tail⟩ := outputsSlice_cons.mp tail
      exact ⟨a,b,(outputsSlice_cons.mp tail).1,trivial⟩)
    (by simp [resumeCells,Algebraic.Record.Valid,admissible]; omega)
  simp only [List.map_cons,resumeCells,List.map_nil,List.cons.injEq] at vals
  exact ⟨t,lit.seq (sub.seq go),fr,vals.1,vals.2.1,vals.2.2.1⟩

def resumeTrim : Block :=
  .seq readResume <| .seq (Segment.locate 19 6 5 10 17) <|
  .seq (.op (.alu .wordAdd 7 ![3,2])) <| .seq (.op (.copy 4 22)) <|
  .seq (.op (.const 0 (.word 0))) (.op (.const 11 (.rational 0)))

theorem resumeTrim_spec (one : s.regs 1 = .inl 1) (ptr : s.regs 19 = .inl (p+3))
    (stride : s.regs 6 = .inl a) (data : OutputsSlice s.mem p (resumeCells z n d))
    (low : d+n ≤ z) (hi : z ≤ p) (room : p+3+Segment.space a ≤ 2^w) :
    ∃ t, Exec w resumeTrim s t 17 ∧ t.mem = s.mem ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl z ∧
      t.regs 11 = .inr 0 ∧ t.regs 3 = .inl d ∧ t.regs 7 = .inl (d+n) ∧
      t.regs 5 = .inl (Segment.page (p+3) a 17) ∧ t.regs 4 = .inl z := by
  have fit : p+3 < 2^w := (Nat.lt_add_of_pos_right (by unfold Segment.space; positivity)).trans_le room
  obtain ⟨u,go,mem,dst,len,mask⟩ := readResume_spec one ptr data low hi fit
  have reg := Frame.saved go.within
  obtain ⟨v,page,out,fr⟩ := Segment.locate_spec (dst := 5) (tmp := 10) 17
    ((reg 19 rfl).trans ptr) ((reg 6 rfl).trans stride) (by decide) room
  unfold resumeTrim
  refine ⟨_,go.seq <| page.seq <| thenDo 3 (exec_wordAdd
    ((fr.reg 3 (by decide)).trans mask) ((fr.reg 2 (by decide)).trans len) (by omega)) <|
    thenDo 2 (exec_copy (n := z) (by exact (fr.reg 22 (by decide)).trans dst) (by omega)) <|
    thenDo 1 (exec_word (n := 0) (by omega)) exec_zero,fr.mem_eq.trans mem,rfl,
    (fr.reg 1 (by decide)).trans ((reg 1 rfl).trans one),(fr.reg 22 (by decide)).trans dst,rfl,
    (fr.reg 3 (by decide)).trans mask,rfl,out,rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
