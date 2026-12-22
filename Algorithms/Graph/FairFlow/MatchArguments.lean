import Algorithms.Graph.FairFlow.SelectTrim

/-! The entire parent region participates in a matching call. Its
vertex list serves as both key streams. Save the caller's scratch
pointer, region length and projection address before the segment. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}

def openMatch (p : ℕ) : Block :=
  .seq (.op (.const 19 (.word p))) <| .seq (Algebraic.Record.emit 19 1 [22,2,18]) <|
  .seq (.op (.copy 12 3)) <| .seq (.op (.copy 13 14)) <| .seq (.op (.copy 20 2)) <|
  .seq (.op (.alu .wordAdd 15 ![22,2])) <| .seq (.op (.copy 18 5)) <|
  .seq (.op (.copy 5 4)) (.op (.copy 9 7))

theorem ProposalStart.openMatch_spec (start : ProposalStart s a q n h j z d b)
    (dir : a ≤ q) (gap : q+h ≤ j) (lo : j+n ≤ d) (low : d+n ≤ z)
    (hi : z+n ≤ p) (depth : b+1 < 2^w) (space : p+3 < 2^w) :
    ∃ t, Exec w (openMatch p) s t 14 ∧
      ArcInput t q a j (p+3) h n ∧ t.regs 20 = .inl n ∧ t.regs 14 = .inl j ∧
      t.regs 15 = .inl (z+n) ∧ t.regs 18 = .inl (b+1) ∧
      OutputsSlice t.mem p (resumeCells z n d) ∧ Outside s t p 3 := by
  have first := exec_word (s := s) (w := w) (dst := 19) (n := p) (by omega)
  let u := s.set 19 (.inl p)
  have cells : [22,2,18].map u.regs = resumeCells z n d := by
    exact congrArg₂ List.cons start.cap
      (congrArg₂ List.cons start.len (congrArg List.singleton start.tmp))
  obtain ⟨v,write,last,data,reg,keep⟩ := Algebraic.Record.emit_spec (s := u) (ptr := 19) (one := 1)
    (p := p) (w := w) [22,2,18] rfl start.one (by decide) (by decide) space cells
    (by simp [resumeCells,Algebraic.Record.Valid,admissible]; omega)
  have saved := Frame.saved (first.seq write).within
  unfold openMatch
  refine ⟨_,first.seq <| write.seq <|
    thenDo 6 (exec_copy ((saved 3 rfl).trans start.size) (by omega)) <|
    thenDo 5 (exec_copy (n := j) (by exact (saved 14 rfl).trans start.src) (by omega)) <|
    thenDo 4 (exec_copy (n := n) (by exact (saved 2 rfl).trans start.len) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := z) (v := n) (by exact (saved 22 rfl).trans start.cap)
      (by exact (saved 2 rfl).trans start.len) (by omega)) <|
    thenDo 2 (exec_copy (n := b+1) (by exact (saved 5 rfl).trans start.levels) depth) <|
    thenDo 1 (exec_copy (n := q) (by exact (saved 4 rfl).trans start.table) (by omega))
      (exec_copy (n := a) (by exact (saved 7 rfl).trans start.dir) (by omega)),
    ⟨(saved 0 rfl).trans start.zero,(saved 1 rfl).trans start.one,(saved 2 rfl).trans start.len,
      rfl,rfl,rfl,rfl,last⟩,rfl,(saved 14 rfl).trans start.src,rfl,rfl,data.slice,keep⟩

end GraphAlgorithms.Congestion.Network.Regional
