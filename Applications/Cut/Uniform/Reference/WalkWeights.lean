import Applications.Cut.Uniform.Reference.Rated
import Algorithms.Graph.Incidence.WeightedAt

/-! Convert occupations to walk weights. Once the final solve returns,
its reciprocal and right-hand side buffers can hold a fresh edge column. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Registers RAMLib.Online.Flat Cslib.GenericRAM
variable {n m k q w p : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b}
local notation "A" => rateBase n m k p
local notation "B" => Assembly.buffer n m (A)

def walk (b : Board n m (Fin q) (Fin k)) (σ : Active b) (t : RateTape n m) :=
  RateLoop.walkGraph (b.rateSystem (σ.val)) (b.alpha σ)
    (Work.precision n Work.onlineExponent 5) 13 (ticketWidth n) t

def walkWeights (n m k p : ℕ) :=
  let a := rateBase n m k p
  rename (Assembly.scratchRegs.trans (localReg 1)) <|
    Edges.weightedAt .plus m 1 (COO.columns m) (a+m) (Assembly.buffer n m a) (walkAt n m k p)

def Materialized (p : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b)
    (t : RateTape n m) :=
  b.sound σ t ∧
    (∀ i : Fin n, y.2.mem (Assembly.buffer n m (rateBase n m k p)+i.val) =
      .inr (b.occupation σ t i)) ∧
    ∀ e : Fin m, y.2.mem (walkAt n m k p+e.val) = .inr ((b.walk σ t).weight e)

structure WalkReady (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b)
    : Prop extends Assembled p w y b σ where
  wide : ticketWidth n ≤ w
  fit : reserve n m k p < 2^w
  arrays_ready : ∃ t, Materialized p y b σ t

theorem Rated.weights_for (h : Rated p w y b σ) {t : RateTape n m} (ok : b.sound σ t)
    (vec : ∀ i : Fin n, y.2.mem ((B)+i.val) = .inr (b.occupation σ t i)) :
    ∃ z : Exit 25, ExecWithin w (walkWeights n m k p) y.2 z.2 (17*m+10) ∧
      z.1 = y.1 ∧ Assembled p w z b σ ∧ Materialized p z b σ t := by
  let regs := Assembly.scratchRegs.trans (localReg 1)
  have bound : walkAt n m k p+m < 2^w := by
    have room := (max_lt_iff.mp h.fit).1
    unfold Assembly.bound Assembly.front Assembly.next Machine.Stream.frontSize
      COO.width COO.height COO.weights COO.columns at room
    unfold walkAt
    omega
  have low : COO.columns m+m ≤ A := by
    have pow := Nat.two_pow_pos (SparseTests.Pricing.privateBits n m k)
    unfold rateBase SparseTests.Pricing.upper SparseTests.Pricing.arena COO.width COO.height COO.weights
    omega
  have lo : A+m+m+n ≤ walkAt n m k p := Nat.le_add_right ..
  obtain ⟨d,go,out,rest⟩ := Edges.weightedAt_spec (s := view regs y.2)
    (p := walkAt n m k p) (q := (B)) (v := (A)+m) (r := 1) (c := COO.columns m)
    (G := b.rateSystem (σ.val)) (x := b.occupation σ t)
    .plus h.held.packed.table.row h.held.packed.table.col h.arrays.weights vec
    (by unfold COO.columns at low; omega) (by omega) (by omega) le_rfl
    (by unfold COO.columns at low; omega) bound
  let u := merge regs y.2 d
  have run : ExecWithin w (walkWeights n m k p) y.2 u (17*m+10) :=
    (Registers.exec regs (x := y.2) go).within
  have fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) u) (B) :=
    ⟨Frame.saved run 3 (by rfl),Frame.saved run 8 (by rfl),Frame.saved run 17 (by rfl),
      Frame.saved run 18 (by rfl),Frame.saved run 19 (by rfl),
      fun j hj => rest j (.inl (hj.trans_le lo))⟩
  refine ⟨(u.regs 8,u),run,fr.index.trans h.ret.symm,h.toAssembled.keep rfl fr,
    ok,?_,out⟩
  intro i
  exact (rest ((B)+i.val) (.inl (Nat.add_lt_add_left i.isLt _))).trans (vec i)

theorem Rated.weights (h : Rated p w y b σ) :
    ∃ z : Exit 25, ExecWithin w (walkWeights n m k p) y.2 z.2 (17*m+10) ∧
      z.1 = y.1 ∧ WalkReady p w z b σ := by
  obtain ⟨t,ok,vec⟩ := h.vector
  obtain ⟨z,go,eq,ready,arr⟩ := h.weights_for ok vec
  exact ⟨z,go,eq,ready,h.wide,h.fit,t,arr⟩

open RAMLib.Online

def startWalk (n m k p : ℕ) := (rates n m k p).seq (.cpu (walkWeights n m k p))

def startWalkTime (src : Online.Source) (n m : ℕ) := rateTime src n m+(17*m+10)

theorem startWalkTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2) :
    startWalkTime (Source.coin w wide) n m ≤ (n+m)*Work.bits n^106 := by
  have h := Work.bits_two hn
  have le : 17*m+10 ≤ (n+m)*Work.bits n^105 := by
    apply le_trans (b := (n+m)*32) (by omega)
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h 5).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  apply (Nat.add_le_add (rateTime_le wide hn density) le).trans
  rw [← Nat.mul_two,pow_succ _ 105,← mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem Pending.continue_walk {pc H T : ℕ} {prog : Program 25} {score : Score (Exit 25)}
    {wide : 2^1 < 2^w} (h : Pending p w y b σ)
    (place : Placed (Source.coin w wide) prog pc (startWalk n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z : Exit 25, WalkReady p w z b σ → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(startWalk n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (startWalkTime (Source.coin w wide) n m+T) (((n:ℝ)^5)⁻¹+δ) := by
  rw [startWalkTime,Nat.add_assoc]
  apply h.continue_rates place.left timed nn
  intro z rated key
  obtain ⟨u,run,eq,ready⟩ := rated.weights
  have after := done u ready (eq.trans key)
  simp only [startWalk,Flat.Block.size,← Nat.add_assoc] at after
  have joined := Bound.cpu place.right run after
  simpa only [Score.pay,(score.limited timed).1,(score.limited timed).2.1,mul_zero,zero_add] using joined

end UniformCut.RAM.Numerical.Board
