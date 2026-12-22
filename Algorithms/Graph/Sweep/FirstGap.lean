import Algorithms.Graph.Sweep.Theory.First
import Algorithms.Graph.Sweep.Side

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D} {A : ℝ}

def recordGap : Block := .op (.copy 17 3)

def testGap : Block :=
  .branch gapTest (.branch (.test .lt ![18,8]) .skip
    (.branch (belowLength 17 1) recordGap
      (.seq (.op (.alu .wordAdd 10 ![3,3])) (.branch (belowLength 14 10) recordGap .skip)))) .skip

theorem testGap_spec (space : Space w n m) (h : First G x π A k p)
    (one : s.regs 1 = .inl 1) (height : s.regs 14 = .inl n)
    (idx : s.regs 3 = .inl (k+1)) (hk : k+1 < n) (val : s.regs 8 = .inr (price G π (k+1)))
    (prev : s.regs 17 = .inl p) (bound : s.regs 18 = .inr A)
    (test : gapTest.eval w s = some (decide (x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩)))) :
    ∃ d, ExecWithin w testGap s d 8 ∧ ∃ q, First G x π A (k+1) q ∧ d.regs 17 = .inl q := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have := h.le
  by_cases g : Gap x π (k+1)
  case neg =>
    have no := mt (gap_iff k hk).mpr g
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [no])) .skip⟩,
      p,h.miss (fun e => g e.1),prev⟩
  have yes := test.trans (show some (decide (x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩))) = some true
    by simp [(gap_iff k hk).mp g])
  have cmp := lt_eval (K := ℝ) w bound val
  by_cases costly : A < price G π (k+1)
  · exact ⟨s,⟨2,by decide,.branch_pos yes (.branch_pos (cmp.trans (by simp [costly])) .skip)⟩,
      p,h.miss (fun e => costly.not_ge e.2),prev⟩
  have eligible : Eligible G x π A (k+1) := ⟨g,le_of_not_gt costly⟩
  have cheap := cmp.trans (show some (decide (A < price G π (k+1))) = some false by simp [costly])
  have empty := wordLt_eval (by omega : p < 2^w) (by omega : 1 < 2^w) prev one
  have fit : k+1 < 2^w := by omega
  by_cases zero : p = 0
  · exact ⟨_,⟨5,by decide,.branch_pos yes (.branch_neg cheap
      (.branch_pos (empty.trans (by simp [zero])) (exec_copy idx fit)))⟩,
      _,h.take eligible (.inl zero),rfl⟩
  have full := empty.trans (show some (decide (p < 1)) = some false by simp [zero])
  have twice := exec_wordAdd (dst := 10) idx idx (by omega : k+1+(k+1) < 2^w)
  let d := s.set 10 (.inl (k+1+(k+1)))
  have large := wordLt_eval (s := d) (idx := 14) (len := 10)
    (by omega : n < 2^w) (by omega : k+1+(k+1) < 2^w) height rfl
  by_cases hi : n < k+1+(k+1)
  · exact ⟨_,⟨8,le_rfl,.branch_pos yes (.branch_neg cheap (.branch_neg full
      (twice.seq (.branch_pos (large.trans (by simp [hi]))
        (exec_copy (s := d) (a := 3) idx fit)))))⟩,_,h.take eligible (.inr hi),rfl⟩
  exact ⟨d,⟨8,le_rfl,.branch_pos yes (.branch_neg cheap (.branch_neg full
    (twice.seq (.branch_neg (large.trans (by simp [hi])) .skip))))⟩,
    _,h.stay zero (by omega),prev⟩

end
end GraphAlgorithms.Sweep
