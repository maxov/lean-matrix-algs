import MatrixAlgorithms.Banked.Freivalds

namespace RealRAM.Freivalds
noncomputable section
open Random

theorem time (a : Input) (s : Memory) (h : inputs.holds a s) (ω : Tape) (i : ℕ) :
    (program.execute s ω i).result.usage.steps ≤ 60*(1+a.k*(a.n^2+a.n+1)) := by
  refine (measured h ω i).2.2.2.2.trans ?_
  unfold work price
  ring_nf
  omega

theorem zeroTrials (a : Input) (s : Memory) (h : inputs.holds a s) (z : a.k = 0) (ω : Tape) :
    let r := program.execute s ω 0
    r.bits = 0 ∧ r.result.usage.steps = 6 ∧ flag r.result.value = 0 := by
  have e : (run (setReg 3 (.lit 0)) emptyEnv s).value.nat 0 2 = 0 :=
    (Data.nat h (b := 3) (by decide) 0).count.trans z
  simp only [RandomCode.execute,program,RandomCode.law,chain_walk,
    Tree.walk,charge_walk,NatExpr.eval,NatExpr.read,e,repeatUntil]
  exact ⟨trivial,rfl,by change flag (s.writeNat 3 0 0) = 0; simp [flag,Memory.writeNat]⟩
end
end RealRAM.Freivalds
