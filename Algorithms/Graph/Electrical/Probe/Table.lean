import Algorithms.Graph.Electrical.Probe.Cell

namespace GraphAlgorithms.Electrical.Probe
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m q w p : ℕ} {s t : D} {G : Graph n m} {A Y : Mat q n} {c : Vec m}

def columns : Block :=
  .seq (.op (.copy 15 4)) <| .seq COO.locate <|
  .seq (.op (.copy 4 13)) <| .seq (.op (.copy 16 13)) <|
  .seq (.op (.copy 13 2)) <| .seq (.op (.copy 14 22)) (.op (.alu .wordMul 2 ![2,22]))

theorem columns_spec (h : Batch G A c s) (space : Space n m q w) :
    ∃ d, Exec w columns s d 16 ∧ Args n m q d ∧ Bounds d (m*q) ∧
      d.regs 4 = .inl (result n m q) ∧ d.regs 16 = .inl (result n m q) ∧
      d.regs 13 = .inl m ∧ d.mem = s.mem := by
  have room := space.output
  have before : start n m q ≤ result n m q := by unfold result solved inv; omega
  unfold start caps data at before
  have mf : m < 2^w := by omega
  have rf : result n m q < 2^w := by omega
  have copy := exec_copy (dst := 15) h.base (by unfold result at room; omega : solved n m q < 2^w)
  obtain ⟨a,loc,u,mem⟩ := COO.locate_spec (s := s.set 15 (.inl (solved n m q))) (z := m)
    h.zero h.input.size (by unfold COO.width; omega : COO.width m < 2^w)
  have base := Frame.saved loc.within 15 (by decide)
  have dest := (Frame.saved loc.within 13 (by decide)).trans h.dest
  have count := (Frame.saved loc.within 22 (by decide)).trans h.count
  have cap := (Frame.saved loc.within 21 (by decide)).trans h.cap
  have dim := (Frame.saved loc.within 17 (by decide)).trans h.dim
  unfold columns
  refine ⟨_,thenDo 15 copy <| thenDo 5 loc <| thenDo 4 (exec_copy dest rf) <|
    thenDo 3 (exec_copy (by exact dest) rf) <| thenDo 2 (exec_copy (by exact u.len) mf) <|
    thenDo 1 (exec_copy (by exact count) space.rows)
      (exec_wordMul (i := m) (j := q) (by exact u.len) (by exact count) mf space.rows (by omega)),
    ⟨u.row,u.col,u.val,cap,dim,base,rfl⟩,⟨u.one,rfl⟩,rfl,rfl,rfl,mem⟩

def publish : Block := .seq columns <| .seq writeHeader (update readSample)

theorem publish_spec (h : Batch G A c s) (space : Space n m q w) :
    ∃ t, Exec w publish s t (16+(6+(1+(m*q*31+2)))) ∧
      slice 16 tableEnc w ⟨m,q,readings G (A * P G) c⟩ t := by
  have room := space.output
  have before : start n m q ≤ solved n m q := by unfold solved inv; omega
  have mf : m < 2^w := by unfold result at room; unfold start at before; omega
  obtain ⟨d,loc,g,hdr,dest,ret,rows,mem⟩ := columns_spec h space
  obtain ⟨a,head,out,regs,frame⟩ := writeHeader_spec hdr dest rows g.count mf space.rows room
  have init : Bounds a (m*q) :=
    ⟨(regs 1 (by decide)).trans hdr.one,(regs 2 (by decide)).trans hdr.len⟩
  let X := readings G (A * P G) c
  have eval : ∃ t, Exec w (update readSample) a t (1+(m*q*31+2)) ∧
      Writes w (update readSample) a (result n m q+3) (m*q) ∧
      Holds t (result n m q+3) (flat X) ∧ Keep a t ∧ Outside a t (result n m q+3) (m*q) := by
    apply update_spec (b := 26) init out.base (by omega) room.le rfl
    intro i b v
    have same (j) (lt : j < result n m q) : b.mem j = s.mem j :=
      (v.rest _ (.inl (by omega))).trans ((frame _ (.inl lt)).trans (congrFun mem _))
    have live := h.input.keep (t := b) (fun j hj => same _ (by unfold result; omega))
    have keep (r) (k : Protected r) (ne : r ≠ 4) := (v.keep r k).trans (regs r ne)
    apply sample_spec (G := G) (c := c) (Y := A * P G) space _ live.edges live.capacity _ i v.idx
    · constructor <;> apply Eq.trans (keep _ (by decide) (by decide))
      · exact g.rows
      · exact g.cols
      · exact g.weights
      · exact g.cap
      · exact g.dim
      · exact g.base
      · exact g.count
    · intro j
      exact (same _ (by unfold result; omega)).trans (h.values j)
  obtain ⟨t,run,_,vals,k,rest⟩ := eval
  exact ⟨_,loc.seq (head.seq run),(out.finish
    ((k 16 (by decide)).trans ((regs 16 (by decide)).trans ret))
    room mf space.rows frame vals rest).1⟩

end
end GraphAlgorithms.Electrical.Probe
