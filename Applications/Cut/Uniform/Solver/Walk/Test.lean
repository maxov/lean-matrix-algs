import Applications.Cut.Uniform.Solver.Walk.Start
import Algorithms.Graph.Incidence.Rayleigh
import Algorithms.Graph.Electrical.Theory.Power.Basic

/-! Check a centered output directly against the resident walk.
An exact-solve identity would not justify the comparison for a rounded solve. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel GraphAlgorithms GraphAlgorithms.Electrical.Power
open RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat Cslib.GenericRAM
open Cslib.GenericRAM.Algebraic
variable {n m k p w v q r c a d i l : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n}
    {s : RAMLib.Online.Flat.Data 25} {words : Pool n m k}

def stopIfGood : CPU 25 :=
  .seq (.op (.alu .wordAdd 23 ![23,1])) <| .seq (.op (.const 2 (.rational 0))) <|
  .branch (.test .lt ![2,11])
    (.branch (.test .lt ![11,7]) .skip (.op (.const 24 (.word 0)))) .skip

theorem stopIfGood_spec (idx : s.regs 23 = .inl i) (limit : s.regs 24 = .inl l)
    (fit : i+1 < 2^v) (one : s.regs 1 = .inl 1)
    (energy : s.regs 7 = .inr (G.energy x)) (norm : s.regs 11 = .inr (dotProduct x x)) :
    ∃ t, ExecWithin v stopIfGood s t 6 ∧ t.regs 23 = .inl (i+1) ∧
      ((Good G x ∧ t.regs 24 = .inl 0) ∨ (¬Good G x ∧ t.regs 24 = .inl l)) ∧
      t.mem = s.mem ∧ ∀ j, RateLoop.persistent j → t.regs j = s.regs j := by
  let t := (s.set 23 (.inl (i+1))).set 2 (.inr 0)
  have pos := lt_eval (K := ℝ) (s := t) (a := 2) (b := 11) (x := 0) (y := dotProduct x x) v rfl norm
  have small := lt_eval (K := ℝ) (s := t) (a := 11) (b := 7) (x := dotProduct x x)
    (y := G.energy x) v norm energy
  suffices h : ∃ t, ExecWithin v stopIfGood s t 6 ∧ t.regs 23 = .inl (i+1) ∧
      ((Good G x ∧ t.regs 24 = .inl 0) ∨ (¬Good G x ∧ t.regs 24 = .inl l)) ∧ t.mem = s.mem by
    obtain ⟨u,run,out,ok,mem⟩ := h
    exact ⟨u,run,out,ok,mem,fun j hj =>
      Frame.saved run j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl)⟩
  by_cases hp : 0 < dotProduct x x
  case neg =>
    exact ⟨t,⟨4,by decide,exec_wordAdd (dst := 23) idx one fit |>.seq
      (exec_zero.seq (.branch_neg (pos.trans (by simp [hp])) .skip))⟩,rfl,.inr ⟨fun h => hp h.1,limit⟩,rfl⟩
  have yes := pos.trans (show some (decide (0 < dotProduct x x)) = some true by simp [hp])
  by_cases lt : dotProduct x x < G.energy x
  · exact ⟨t,⟨4,by decide,(exec_wordAdd idx one fit).seq (exec_zero.seq
      (.branch_pos yes (.branch_pos (small.trans (by simp [lt])) .skip)))⟩,
      rfl,.inr ⟨fun h => lt.not_ge h.2,limit⟩,rfl⟩
  exact ⟨_,⟨6,le_rfl,(exec_wordAdd idx one fit).seq (exec_zero.seq (.branch_pos yes
    (.branch_neg (small.trans (by simp [lt])) (exec_word (Nat.two_pow_pos v)))))⟩,
    rfl,.inl ⟨⟨hp,le_of_not_gt lt⟩,rfl⟩,rfl⟩

def test (r c a d n m : ℕ) : CPU 25 :=
  .seq (rename regs (Edges.rayleigh n m r c a (d+n))) stopIfGood

theorem test_spec (h : Fixed G words r c a q d p w v s) (vec : Holds (view regs s) (d+n) x)
    (idx : s.regs 23 = .inl i) (limit : s.regs 24 = .inl l) (fit : i+1 < 2^v) :
    ∃ t, ExecWithin v (test r c a d n m) s t (17*m+9*n+26) ∧ t.regs 23 = .inl (i+1) ∧
      ((Good G x ∧ t.regs 24 = .inl 0) ∨ (¬Good G x ∧ t.regs 24 = .inl l)) ∧
      t.mem = s.mem ∧ ∀ j, RateLoop.persistent j → t.regs j = s.regs j := by
  have room := h.room
  have positive := Nat.two_pow_pos w
  obtain ⟨u,⟨j,hj,go⟩,en,norm,one,mem⟩ := Edges.rayleigh_spec (G := G) h.rows h.cols
    h.weights vec (h.hr.trans (Nat.le_add_right ..)) (h.hc.trans (Nat.le_add_right ..))
    (h.ha.trans (Nat.le_add_right ..)) (by omega : 1 < 2^v) (by omega)
  let z := merge regs s u
  have run : ExecWithin v (rename regs (Edges.rayleigh n m r c a (d+n))) s z (17*m+9*n+20) :=
    ⟨j,hj,Registers.exec regs go⟩
  obtain ⟨t,last,seq,check,same,keep⟩ := stopIfGood_spec (s := z) (G := G) (x := x)
    ((Frame.saved run 23 (by rfl)).trans idx) ((Frame.saved run 24 (by rfl)).trans limit)
    fit ((Registers.read regs s u 1).trans one) ((Registers.read regs s u 7).trans en)
      ((Registers.read regs s u 11).trans norm)
  exact ⟨t,(run.seq last).mono (by omega),seq,check,same.trans mem,fun j hj =>
    (keep j hj).trans (Frame.saved run j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl))⟩

end UniformCut.RAM.Walk
