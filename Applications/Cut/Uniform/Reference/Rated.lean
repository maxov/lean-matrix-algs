import Applications.Cut.Uniform.Reference.Rates

/-! The occupation vector occupies the former initial-guess buffer.
All permanent arrays and the incumbent survive the solver calls. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}
local notation "B" => Assembly.buffer n m (rateBase n m k p)

structure Rated (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b)
    : Prop extends Assembled p w y b σ where
  wide : ticketWidth n ≤ w
  fit : reserve n m k p < 2^w
  vector : ∃ t, b.sound σ t ∧ ∀ i : Fin n,
    y.2.mem (Assembly.buffer n m (rateBase n m k p)+i.val) = .inr (b.occupation σ t i)

theorem Pending.rated (h : Pending p w y b σ) {t : RateTape n m} {z : Data 25}
    (ok : b.sound σ t)
    (endAt : RateLoop.Finished (B) (ticketWidth n) y.2 z (b.occupation σ t)) :
    Rated p w (z.regs 8,z) b σ := by
  have fr : Assembly.Preserved (view (localReg 1) y.2) (view (localReg 1) z) (B) :=
    ⟨endAt.regs 3 (.inl rfl),endAt.regs 8 (.inr (.inl rfl)),endAt.regs 17 (by simp [RateLoop.persistent]),
      endAt.regs 18 (by simp [RateLoop.persistent]),endAt.regs 19 (by simp [RateLoop.persistent]),
      fun j hj => endAt.frame j (.inl hj)⟩
  exact ⟨h.toAssembled.keep rfl fr,h.wide,h.held.fit,t,ok,endAt.vector⟩

theorem rate_risk_le (hn : 2 ≤ n) :
    (RateLoop.rounds n + 1 : ℝ) * (4/(tickets n : ℝ)) ≤ ((n:ℝ)^5)⁻¹ := by
  apply le_trans _ (Adaptive.confidence_bound hn Work.onlineExponent 5)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : RateLoop.rounds n ≤ Work.bits n := by simpa using Work.rate_calls (List.finRange n)
  have b := Work.bits_pos n
  have high : Work.bits n ≤ (Work.bits n ^ Work.onlineExponent)^4 :=
    (Nat.le_self_pow (by decide : Work.onlineExponent ≠ 0) _).trans
      (Nat.le_self_pow (by decide) _)
  have : RateLoop.rounds n + 1 ≤ Retry.slots n Work.onlineExponent 5 := by
    unfold Retry.slots
    have low := Nat.mul_le_mul_right ((Work.bits n ^ Work.onlineExponent)^4)
      (show 2 ≤ 400*(3*Work.onlineExponent+5+4) by omega)
    omega
  exact_mod_cast this

theorem Pending.continue_rates (h : Pending p w y b σ)
    (place : Placed (Source.coin w wide) prog pc (Board.rates n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z : Exit 25, Rated p w z b σ → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(Board.rates n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (rateTime (Source.coin w wide) n m+T) (((n:ℝ)^5)⁻¹+δ) := by
  apply (h.rates (H := H) (T := T) place timed (fun t => SC.miss (b.sound σ t) + δ)
    (fun t bad => by simp [SC.miss,bad,nn]) (by
      intro t z ok endAt
      rw [show SC.miss (b.sound σ t) = 0 by simp [SC.miss,ok],zero_add]
      exact done (z.regs 8,z) (h.rated ok endAt)
        ((endAt.regs 8 (.inr (.inl rfl))).trans h.ret.symm))).mono le_rfl le_rfl
  rw [SC.DrawLaw.add,SC.DrawLaw.const]
  exact add_le_add ((b.rate_risk σ).trans (rate_risk_le b.hn)) le_rfl

end UniformCut.RAM.Numerical.Board
