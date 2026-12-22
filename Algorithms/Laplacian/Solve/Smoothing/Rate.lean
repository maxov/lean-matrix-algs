import Algorithms.Laplacian.Solve.Smoothing.Theory
import Algorithms.Matrix.Vector.Extrema
import Algorithms.Matrix.Operator.Call

/-! Compute the reciprocal step size on the machine. An empty graph
has maximum degree zero, so the program skips the first-element load. -/
namespace GraphAlgorithms.Smoothing
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m p w : ℕ} {s : D} (G : Graph n m)

def peak : Block :=
  .branch (belowLength 0 2) (extremum (takeMax 11 8)) (.op (.const 11 (.rational 0)))

theorem peak_spec (zero : s.regs 0 = .inl 0) (head : Bounds s n) (base : s.regs 4 = .inl p)
    (room : p+n < 2^w) (data : Holds s p G.degree) :
    ∃ t, ExecWithin w peak s t (7*n+3) ∧ t.regs 11 = .inr (maxDegree G) ∧ t.mem = s.mem := by
  have fit : n < 2^w := by omega
  have test := belowLength_eval fit (Nat.zero_le _) zero head.len
  cases n with
  | zero =>
    refine ⟨_,(exec_zero (dst := 11)).within.branch_neg (test.trans rfl),?_,rfl⟩
    simp [Data.set,maxDegree]
  | succ n =>
    obtain ⟨t,y,run,val,best,_,mem⟩ := maximum_spec head base fit room.le data
    exact ⟨t,(run.branch_pos (test.trans rfl)).mono (by omega),
      by rw [maxDegree,best.csSup_eq]; exact val,mem⟩

def reciprocal : Block :=
  .seq (.op (.alu .add 11 ![11,11])) <| .seq (.op (.const 8 (.rational 1))) <|
  .seq (.op (.alu .add 11 ![8,11])) (.op (.alu .div 15 ![8,11]))

theorem reciprocal_spec (w : ℕ) (high : s.regs 11 = .inr (maxDegree G)) :
    ∃ t, Exec w reciprocal s t 4 ∧ t.regs 15 = .inr (bound G)⁻¹ ∧ t.mem = s.mem := by
  have pos : 0 < bound G := zero_lt_one.trans_le (one_le_bound G)
  unfold reciprocal
  refine ⟨_,thenDo 3 (exec_add high high) <| thenDo 2 exec_one <|
    thenDo 1 (exec_add (x := 1) (y := maxDegree G+maxDegree G) rfl rfl)
      (exec_div (x := 1) rfl rfl pos.ne'),?_,rfl⟩
  rw [← one_div]
  rfl

def chooseRate : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 20)) (.seq peak reciprocal)

theorem choose_spec (head : Header s n) (base : s.regs 20 = .inl p)
    (room : p+n < 2^w) (data : Holds s p G.degree) :
    ∃ t, ExecWithin w chooseRate s t (7*n+9) ∧ t.regs 15 = .inr (bound G)⁻¹ ∧
      (∀ i, Live i → i ≠ 15 → t.regs i = s.regs i) ∧ t.mem = s.mem := by
  have a := exec_copy (dst := 2) head.rows (by omega : n < 2^w)
  have b := exec_copy (s := s.set 2 (.inl n)) (dst := 4) (a := 20) (n := p) base
    (by omega : p < 2^w)
  let d := (s.set 2 (.inl n)).set 4 (.inl p)
  obtain ⟨e,run,high,mem⟩ := peak_spec G (s := d) head.zero ⟨head.one,rfl⟩ rfl room data
  obtain ⟨t,div,rate,same⟩ := reciprocal_spec G w high
  have init := a.within.seq (b.within.seq run)
  have k := preserves init (show saves (.seq (.op (.copy 2 14)) (.seq (.op (.copy 4 20)) peak)) from by decide)
  refine ⟨_,(a.within.seq (b.within.seq (run.seq div.within))).mono (by omega),rate,?_,same.trans mem⟩
  intro i live ne
  refine Eq.trans (Frame.reg_of_untouched div.within i ?_) (k i live)
  intro op hop
  simp [reciprocal] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> simp [Frame.destination] <;>
    rintro rfl <;> first | exact ne rfl | revert live; decide

end
end GraphAlgorithms.Smoothing
