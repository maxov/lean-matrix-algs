import RealRAM.RichardsonFlat
import RealRAM.WireChecks
import RealRAM.ReadFootprint
import RealRAM.DotAgreement
import RealRAM.RandomChecks
import RealRAM.CallTrace
import RealRAM.BitTape
import RealRAM.FlatBalance
import RealRAM.FlatBilinear
import RealRAM.BitDot
import RealRAM.Freivalds
import RealRAM.Clients
import RealRAM.Movement
import RealRAM.Sampler
import RealRAM.IntegerDot

namespace RealRAM.PhaseTwo
noncomputable section
open Richardson

example : (Operator.dense 0).service.setupTime = fun _ => 0 := rfl
example : (Operator.sparse 0).service.setupTime = fun _ => 0 := rfl
example : (Operator.sparse 0).bilinear.program = Bilinear.sparseAlgorithm.program := rfl
example : (Operator.dense 0).bilinear.program = Bilinear.denseAlgorithm.program := rfl
example : ¬ (Operator.dense 0).service.query.writes (.scalar 0) := by
  intro h
  have := (Operator.dense 0).writes 1 3 _ h
  contradiction

example : Shared.legal 3 [.applyA,.add,.norm] = false := by decide
example : Shared.legal 0 [.applyA,.norm,.add] = false := by decide
example : Shared.legal 3 [.applyA,.applyA,.norm,.add] = false := by decide
example : Shared.legal 2 [.applyA,.norm,.add] = false := by decide
example : (Shared.plan (Operator.dense 0) Shared.reuse).lower.time =
    (Shared.plan (Operator.dense 0) Shared.fresh).lower.time := rfl
example : (Shared.plan (Operator.sparse 0) Shared.reuse).lower.time =
    (Shared.plan (Operator.sparse 0) Shared.fresh).lower.time := rfl
example : Clients.addition.impl.program = VectorAdd.program := rfl
example : Clients.addTwice.impl.program = VectorAdd.twiceAlgorithm.program := rfl
example : Clients.innerProduct.time = fun a => Dot.budget a.n := rfl

theorem underbudget (a : PairInput) (s : Memory) (h : Library.pairs.holds a s) :
    ¬ (run Clients.addition.impl.program emptyEnv s).usage.steps ≤ 2 + 9*a.n :=
  VectorAdd.undercharge a s h

-- Unsupported synthesis is a tactic test, with no impossibility claim.
example (_p : PairInput → Bool) : True := by
  fail_if_success
    have : Realization Library.pairs Library.sumOut
        (GraphOf fun a => ⟨a.n,fun i => (a.x i)⁻¹⟩) false := by ram_synth
  fail_if_success
    have : Realization Library.pairs Library.sumOut
        (GraphOf fun a => ⟨a.n,if _p a then a.x else a.y⟩) false := by ram_synth
  trivial

theorem zeroIterations {F G : Family} (S : System F G) (z : Input F G) (h : z.k = 0) :
    solve S z = ⟨z.n,z.x⟩ ∧ (construct S).time z = 3 := by
  rw [exactBudget,solve,h]
  simp [richardson]

example : ¬ Valid (fun _ => 3) := fun h => h.2 rfl
example : ¬ Valid (fun _ => 0) := fun h => (h.1 .image).1.1 rfl
example : (constructAt denseSystem (allocate false)).time = (Clients.solver denseSystem).time :=
  placementIndependent _ _

theorem solverAnswer {F G : Family} (S : System F G) (z : Input F G) (s : Memory)
    (h : (inputs S).holds z s) :
    outputs.holds (solve S z) (run (Clients.solver S).impl.program emptyEnv s).value := by
  obtain ⟨⟨_,_,rfl,out⟩,_⟩ := (Clients.solver S).impl.correct z s h
  exact out

example {F G : Family} (S : System F G) (z : Input F G) (s : Memory)
    (h : (inputs S).holds z s) (k : z.k = 0) :
    outputs.holds ⟨z.n,z.x⟩ (run (Clients.solver S).impl.program emptyEnv s).value := by
  rw [← (zeroIterations S z k).1]
  exact solverAnswer S z s h

example {F G : Family} (S : System F G) (z : Input F G) (s : Memory)
    (h : (inputs S).holds z s) (hz : z.n = 0) :
    outputs.holds ⟨z.n,z.x⟩ (run (Clients.solver S).impl.program emptyEnv s).value := by
  obtain ⟨n,a,d,b,x,e,k⟩ := z
  dsimp only at hz
  subst n
  have eq : solve S ⟨0,a,d,b,x,e,k⟩ = ⟨0,x⟩ :=
    congrArg (Packed.mk 0) (Subsingleton.elim _ _)
  rw [← eq]
  exact solverAnswer _ _ _ h

example (z : Input Dense.Mat Operator.Diag) (s : Memory)
    (h : (inputs denseSystem).holds z s) (k : z.k = 1) :
    outputs.holds ⟨z.n,(step denseSystem z).x⟩
      (run (Clients.solver denseSystem).impl.program emptyEnv s).value := by
  have e := solverAnswer _ _ _ h
  rw [solve,k] at e
  exact e

example (z : Input Bilinear.Entries Operator.Diag) (s : Memory)
    (h : (inputs sparseSystem).holds z s) (k : z.k = 2) :
    outputs.holds ⟨z.n,(step sparseSystem (step sparseSystem z)).x⟩
      (run (Clients.solver sparseSystem).impl.program emptyEnv s).value := by
  have e := solverAnswer _ _ _ h
  rw [solve,k] at e
  exact e

example {n : ℕ} (b x : Vec n) : richardson id id b x 1 1 = b := by
  simp [richardson]
example {n : ℕ} (b x : Vec n) : richardson id id b x 1 2 = b := by
  simp [richardson,Function.iterate_succ_apply']
example (k : ℕ) (x b : Vec 0) : richardson id id b x 1 k = x := Subsingleton.elim _ _

open Random.Sample
example (s : Memory) (h : s.nat 0 0 = 1) (g : s.nat 0 1 = 0) :
    mass s none = 1 := by rw [failure (by decide : 0 < 1) h g,pow_zero]
example (s : Memory) (h : s.nat 0 0 = 1) (g : s.nat 0 1 = 1) :
    mass s (some 0) = 1 := by
  rw [successful (by decide : 0 < 1) h g _ (by decide)]
  norm_num [reject,width]
example (b : ℕ) : reject (2^b) = 0 := by
  simp [reject,width,Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem three (s : Memory) (h : s.nat 0 0 = 3) (g : s.nat 0 1 = 2) :
    mass s none = 1/16 ∧ ∀ i < 3, mass s (some i) = 5/16 := by
  have w : width 3 = 2 := by
    apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 1)).mpr (by decide)
  constructor
  · rw [failure (by decide : 0 < 3) h g]
    norm_num [reject,w]
  intro i hi
  rw [successful (by decide : 0 < 3) h g _ hi]
  norm_num [reject,w]

open Rational
example : (Fraction.div ⟨2,3,by decide⟩ ⟨5,7,by decide⟩).den = 15 := by decide
example : Fraction.below ⟨2,3,by decide⟩ ⟨5,7,by decide⟩ = true := by decide
example : (Fraction.div ⟨2,3,by decide⟩ Fraction.zero).value = 0 := by
  rw [Fraction.value_div]
  simp [Fraction.zero,Fraction.value]

example : IntegerDot.dot (n := 0) 0 0 = 0 := by simp [IntegerDot.dot]
example : IntegerDot.dot (n := 2) ![2,-2] ![-3,-3] = 0 := by
  simp [IntegerDot.dot,Fin.sum_univ_two]

end
end RealRAM.PhaseTwo
