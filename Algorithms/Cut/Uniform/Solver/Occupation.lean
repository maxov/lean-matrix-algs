import Algorithms.Cut.Uniform.Solver.RateLoop
import Algorithms.Machine.Approximation.Root
import Algorithms.Machine.Algebraic.Formula.Map

/-! Update the occupation vector in the buffer of a checked solve.
Register one holds the solve precision, eleven the vertex count and
thirteen the base address of the vector data. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Approximation Conditioning MatrixAlgorithms
variable {n m k p j w b : ℕ}

def roots : Code real 15 :=
  .seq (.op (.const 12 (.word 1))) <|
  .seq (.op (.alu .wordAdd 1 ![1,1])) <| .seq (.op (.alu .wordAdd 1 ![1,1])) <|
  .seq (.op (.alu .wordAdd 1 ![1,12])) Root.unary.map

def rootTime (n p : ℕ) := 1+(1+(1+(1+Root.unary.mapCost (SDD.rootSteps p) n)))

theorem rootTime_le (hn : 0 < n) (hp : 0 < p) :
    rootTime n (solverBits p 13) ≤ 4000*n*p := by
  change 1+(1+(1+(1+(1+(n*(2+(5+((p*(92+13)*4+1)*(7+2)+2)+1)+3+2)+2))))) ≤ _
  have : n ≤ n*p := Nat.le_mul_of_pos_right _ hp
  ring_nf
  omega

theorem roots_spec {s : Data real 15} {prec : ℕ}
    (arg : s.regs 1 = .inl prec) (len : s.regs 11 = .inl n) (base : s.regs 13 = .inl b)
    (fit : SDD.rootSteps prec < 2^w) (room : b+n < 2^w) (y : Vec n)
    (input : ∀ i, s.mem (b+i.val) = .inr (y i)) :
    ∃ t, Exec w roots s t (rootTime n prec) ∧
      (∀ i, t.mem (b+i.val) = .inr (SDD.roundedRoot prec (y i))) ∧
      (∀ a, a < b ∨ b+n ≤ a → t.mem a = s.mem a) := by
  unfold SDD.rootSteps at fit
  let u := (((s.set 12 (.inl 1)).set 1 (.inl (prec+prec))).set 1
    (.inl (prec+prec+(prec+prec)))).set 1 (.inl (prec+prec+(prec+prec)+1))
  have k : u.regs 1 = .inl (SDD.rootSteps prec) := by
    rw [SDD.rootSteps,show prec*4 = prec+prec+(prec+prec) by omega]
    rfl
  have wide : 1 < 2^w := by omega
  obtain ⟨t,h,_,out,_,rest⟩ := Formula.Unary.map_spec (f := Root.unary) (by decide)
    k len rfl base wide fit (by omega) room.le y input
  exact ⟨_,exec_word wide |>.seq ((exec_wordAdd (u := prec) (v := prec) (by exact arg)
    (by exact arg) (by omega : prec+prec < 2^w)).seq
      ((exec_wordAdd (u := prec+prec) (v := prec+prec) rfl rfl
        (by omega : prec+prec+(prec+prec) < 2^w)).seq
        ((exec_wordAdd (u := prec+prec+(prec+prec)) (v := 1) rfl rfl
          (by omega : prec+prec+(prec+prec)+1 < 2^w)).seq h))),out,rest⟩

theorem next_occupation (G : GraphAlgorithms.Graph n m) (α : Vec n) (a : Tape n m k)
    (r : Fin (rounds n)) {s : Data real 15}
    (arg : s.regs 1 = .inl (solverBits p j)) (len : s.regs 11 = .inl n)
    (base : s.regs 13 = .inl b) (fit : SDD.rootSteps (solverBits p j) < 2^w)
    (room : b+n < 2^w)
    (input : ∀ i, s.mem (b+i.val) = .inr ((outputs G α p j w a r).getD 0 i)) :
    ∃ t, Exec w roots s t (rootTime n (solverBits p j)) ∧
      (∀ i, t.mem (b+i.val) = .inr (occupation G α p j w a (r.val+1) i)) ∧
      (∀ i, i < b ∨ b+n ≤ i → t.mem i = s.mem i) := by
  simpa only [occupation,outputs,step,dite_eq_left r.isLt] using
    roots_spec arg len base fit room ((outputs G α p j w a r).getD 0) input

end UniformCut.RAM.RateLoop
