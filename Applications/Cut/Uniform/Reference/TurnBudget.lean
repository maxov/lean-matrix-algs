import Applications.Cut.Uniform.Reference.TurnInputs

/-! One success event for the joint input. The conditional risk
includes all rate solves, the shared walk supply and the probe batch. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms.Elim RAMLib RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}
local notation "P" => Work.precision n Work.onlineExponent 5

theorem stateReady (b : Board n m (Fin q) (Fin k)) : Numerical.Ready b (Labels b) :=
  fun s => (b.rateSystem s).nonneg

def viable (b : Board n m (Fin q) (Fin k)) (σ : Active b) (a : Turn n m) :=
  Numerical.Successful b b.stateReady (P) (ticketWidth n) (σ.val) a

def turnRisk (n : ℕ) :=
  (RateLoop.rounds n+1 : ℝ)*(4/(tickets n : ℝ))+5*Work.share (Work.precision n Work.onlineExponent 5)

theorem turnRisk_le (hn : 2 ≤ n) : turnRisk n ≤ 3*((n:ℝ)^5)⁻¹ := by
  have h := Work.bits_pos n
  have cost := Numerical.budget (N := 1) hn (d := Work.onlineExponent) (by decide)
    (by have : 0 < (Work.bits n^Work.onlineExponent)^3 := by positivity
        omega) 5
  simpa only [Nat.cast_one,one_mul] using! cost

theorem viable_risk (b : Board n m (Fin q) (Fin k)) (σ : Active b) :
    (Numerical.draw b b.stateReady .binary (P) (ticketWidth n) (tickets n)
      (σ.val)).mean (fun a => SC.miss (b.viable σ a)) ≤ turnRisk n := by
  have hw := stream_width b.hn (show m ≤ n^2 by simpa using b.cert.length_bound)
  exact success_risk b b.stateReady .binary (ticketWidth n) Work.onlineExponent 5
    (Adaptive.confidence_pos b.hn Work.onlineExponent 5)
    (Incidence.Machine.Stream.width_limits hw).1 (σ.val)

def PreparedTurn (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) :=
  ∃ a : Turn n m, Sampled p w y b σ a ∧ b.viable σ a

theorem Pending.prepare_turn (h : Pending p w y b σ)
    (place : Placed (Source.coin w wide) prog pc (generate n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z, PreparedTurn p w z b σ → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(generate n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (generateTime (Source.coin w wide) n m+T) (turnRisk n+δ) := by
  apply (h.generate_spec (H := H) (T := T) b.stateReady place timed
    (fun a => SC.miss (b.viable σ a) + δ) (by
      intro a bad
      have fail : ¬ b.viable σ a := fun ok => bad ok.2.1
      simp [SC.miss,fail,nn]) (by
      intro a z sampled eq
      by_cases ok : b.viable σ a
      · rw [show SC.miss (b.viable σ a) = 0 by simp [SC.miss,ok],zero_add]
        exact done z ⟨a,sampled,ok⟩ eq
      exact (Bound.late timed).mono le_rfl le_rfl (by simp [SC.miss,ok,nn]))).mono le_rfl le_rfl
  rw [SC.DrawLaw.add,SC.DrawLaw.const]
  exact add_le_add (viable_risk b σ) le_rfl

theorem generateTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2) :
    generateTime (Source.coin w wide) n m ≤ (n+m)*Work.bits n^107 := by
  have h := Work.bits_two hn
  have pos := Work.bits_pos n
  let A := (n+m)*Work.bits n^94
  have ticket : 5+WordTable.time (Source.coin w wide) (Walk.size n m (tickets n))
      (Walk.bits n m (tickets n)) ≤ 3*ticketTime n m := WordTable.time_le wide _ _
  have allowance : ticketTime n m + streamDeadline n m ≤ A*9 := by
    unfold A
    rw [Nat.mul_assoc]
    exact ticket_bound hn density
  have probe := Grid.Coordinates.Decoder.batchTime_le wide n m (P)
  have cap : Grid.Coordinates.Decoder.total n m (P) ≤ A :=
    (probe_budget m hn).2.2.trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right pos (by decide)))
  have extra : Walk.freshTime (Source.coin w wide) n m (tickets n) (P) ≤
      (n+m)*Work.bits n^106 := by
    apply le_trans (b := A*Work.bits n^12)
    · have factor := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h 12)
      unfold Walk.freshTime
      omega
    unfold A
    rw [Nat.mul_assoc,← pow_add]
  apply (Nat.add_le_add (startWalkTime_le wide hn density) extra).trans
  rw [← Nat.mul_two,pow_succ _ 106,← mul_assoc]
  exact Nat.mul_le_mul_left _ h

end UniformCut.RAM.Numerical.Board
