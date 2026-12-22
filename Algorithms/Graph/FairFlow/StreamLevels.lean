import Algorithms.Graph.FairFlow.BuildLevels
import Algorithms.Machine.Memory.Scratch

/-! Stream refined partitions into a separate owner page. The input
header holds the number of transitions and a scratch pointer. Only
the label arrays, destination page and scratch region may change. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Indexed MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {n m w q p a : ℕ} {s : D}

def beginScan (q : ℕ) : Block :=
  .seq (.op (.const 6 (.word q))) <| .seq (Record.read 6 1 [12,7]) <|
  .seq (.op (.alu .wordAdd 13 ![12,1])) <| .seq (.op (.alu .wordMul 8 ![12,2]))
    (.op (.alu .wordAdd 6 ![6,8]))

theorem beginScan_spec (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (count : s.mem q = .inl m) (addr : s.mem (q+1) = .inl a)
    (small : m+1 < 2^w) (fit : n < 2^w) (space : q+2+m*n ≤ a) (room : a < 2^w) :
    ∃ d, Exec w (beginScan q) s d 8 ∧ Refinement.Head n a w m (q+2+m*n) d ∧
      d.regs 13 = .inl (m+1) ∧ d.mem = s.mem := by
  have start := exec_word (s := s) (dst := 6) (by omega : q < 2^w)
  let z := s.set 6 (.inl q)
  obtain ⟨d,read,ptr,vals,keep,mem⟩ := Record.read_spec (s := z) (ptr := 6) (one := 1)
    [12,7] (p := q) rfl head.one (by decide) (by decide) (by decide) (by decide)
    (by simp; omega : q+([12,7] : List Reg).length < 2^w)
    (vs := [.inl m,.inl a]) rfl ⟨count,addr,trivial⟩
    (by simp [Record.Valid,admissible]; omega)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,List.length_cons,List.length_nil] at vals ptr
  obtain ⟨num,table,_⟩ := vals
  have one := (keep 1 (by decide) (by decide)).trans head.one
  have len := (keep 2 (by decide) (by decide)).trans head.len
  have inc := exec_wordAdd (dst := 13) num one small
  let u := d.set 13 (.inl (m+1))
  have mul := exec_wordMul (s := u) (a := 12) (b := 2) (dst := 8) (i := m) (j := n)
    num len (by omega : m < 2^w) fit (by omega)
  have move := exec_wordAdd (x := u.set 8 (.inl (m*n))) (a := 6) (b := 8) (dst := 6)
    (u := q+2) (v := m*n) ptr rfl (by omega : q+2+m*n < 2^w)
  exact ⟨_,start.seq (read.seq (inc.seq (mul.seq move))),
    ⟨⟨one,len⟩,(keep 0 (by decide) (by decide)).trans zero,rfl,table,num,by omega⟩,rfl,mem⟩

def beginTable : Block :=
  .seq (.op (.copy 5 6)) <| .seq (.op (.copy 6 1)) <| .seq (.op (.copy 4 15)) <|
  .seq (.op (.copy 7 15)) (.op (.copy 12 13))

theorem beginTable_spec (h : Refinement.Head n a w 0 q s) (num : s.regs 13 = .inl m)
    (dst : s.regs 15 = .inl p) (small : m < 2^w) (before : q ≤ p) (room : p < 2^w) (pos : 0 < p) :
    ∃ d, Exec w beginTable s d 5 ∧ Levels.Cursor n 1 p q p m d ∧ d.mem = s.mem := by
  unfold beginTable
  refine ⟨_,thenDo 4 (exec_copy h.here (by omega : q < 2^w)) <|
    thenDo 3 (exec_copy (n := 1) ?_ (by omega)) <|
    thenDo 2 (exec_copy (n := p) ?_ room) <|
    thenDo 1 (exec_copy (n := p) ?_ room) (exec_copy (n := m) ?_ small),
    ⟨⟨h.one,h.len⟩,h.zero,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  all_goals first | exact h.one | exact dst | exact num

def stream (q : ℕ) : Block :=
  .seq (beginScan q) (.seq Refinement.scan (.seq beginTable Levels.table))

def streamInput (a : ℕ) (P : V → V) (ps : List (V → V)) : Cells :=
  .inl ps.length :: .inl a :: (P :: ps).flatMap (Refinement.row (Fintype.equivFin V))

omit [DecidableEq V] in
theorem stream_length (a : ℕ) (P : V → V) (ps : List (V → V)) :
    (streamInput a P ps).length = (ps.length+1)*Fintype.card V+2 := by
  rw [streamInput,List.length_cons,List.length_cons,
    Record.cells_length _ (Refinement.row_length _),List.length_cons]

theorem stream_spec (P : V → V) (ps : List (V → V)) (head : Bounds s (Fintype.card V))
    (zero : s.regs 0 = .inl 0) (dst : s.regs 15 = .inl p)
    (val : s.regs 14 = .inl ((ps.length+1)*Fintype.card V+1))
    (input : OutputsSlice s.mem q (streamInput a P ps))
    (before : q+(streamInput a P ps).length ≤ p)
    (gap : p+(ps.length+2)*(Fintype.card V+1) ≤ a)
    (room : a+Fintype.card V*Fintype.card V < 2^w) :
    ∃ t, ExecWithin w (stream q) s t (time (Fintype.card V) ps.length) ∧
      OutputsSlice t.mem p (Balance.queryCells (layers (concreteLevels (Fintype.equivFin V) P ps))) ∧
      ∀ j < a, j < q+2 ∨ p+(ps.length+2)*(Fintype.card V+1) ≤ j → t.mem j = s.mem j := by
  rw [stream_length,Nat.succ_mul] at before
  rw [streamInput,outputsSlice_cons,outputsSlice_cons] at input
  have le : ps.length+2 ≤ (ps.length+2)*(Fintype.card V+1) := Nat.le_mul_of_pos_right _ (by omega)
  have small : ps.length+1 < 2^w := by omega
  have fit : Fintype.card V < 2^w := by omega
  obtain ⟨d,start,cur,num,mem⟩ := beginScan_spec head zero input.1 input.2.1 small fit
    (by omega) (by omega)
  obtain ⟨z,scan,h,data,fr⟩ := Refinement.scan_spec (Fintype.equivFin V) fit room P ps cur
    (by omega) (by rw [mem]; exact input.2.2)
  have run := start.within.seq scan
  obtain ⟨u,init,ready,keep⟩ := beginTable_spec h ((Frame.saved scan 13 (by decide)).trans num)
    ((Frame.saved run 15 (by rfl)).trans dst) small (by omega) (by omega) (by omega)
  have high := (Frame.saved (run.seq init.within) 14 (by rfl)).trans val
  obtain ⟨t,write,_,out,rest⟩ := write_spec (w := w) P ps ready high (by omega)
    (by rw [Nat.succ_mul]; omega) (by rw [keep]; exact data)
  refine ⟨t,(start.within.seq (scan.seq (init.within.seq write))).mono
    (le_of_eq (by unfold time; ring)),out,?_⟩
  intro j lt sep
  rw [rest j (by omega),keep,fr j lt (by omega),mem]

end GraphAlgorithms.Congestion.Network.LevelOrder
