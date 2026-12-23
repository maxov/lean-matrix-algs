import Applications.Discrepancy.Rounding.RoundLevels

/-! One direction per update, all levels and both candidate
orientations, and the original early exits for the actual selection
calls. Matrix construction and evaluation of potentials are separate. -/
namespace MatrixDiscrepancy.Algorithm.Input
open StepCount StepCount.Halving
noncomputable section

variable {n d r k b m : ℕ} (a : Input n d r)

def roundTime (b : ℕ) := searchTime b+2000*b^66*extraBound b

theorem round_calls :
    let b := limit n d
    ∃ (y : a.Space) (q : a.Space → ℚ), a.round = some y.output ∧ Goal r a.A a.z y.output ∧
      ∀ w, Width b w → ∃ t, Calls (a.searcher a.pickColumn) b q a.active a.Prepared w
        a.initial y t ∧ t ≤ roundTime b := by
  obtain ⟨y,q,eq,goal,bound,exec⟩ := a.search_calls a.pickColumn a.prepare
  refine ⟨y,q,eq,goal,fun w hw => ?_⟩
  obtain ⟨t,run,le⟩ := exec w hw
  exact ⟨_,run,le.trans (Nat.add_le_add_right bound _)⟩

theorem update_bound (b : ℕ) :
    29+41*(32*Nat.clog 2 b)+extraBound b ≤ 350000*(b+1)^4 := by
  have small (n : ℕ) : Nat.clog 2 n ≤ n :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le
  have le := small b
  have hd := (depth_le b).trans (Nat.mul_le_mul_left _ le)
  have count := (Nat.sub_le (depth b) 1).trans hd
  unfold extraBound
  apply le_trans (b := 29+41*(32*b)+(11900*(b+1)^4+32*b*levelPrice b (32*b) b))
  · have := scanBudget_le b
    unfold levelPrice motionTime
    gcongr
  · apply le_trans (b := 29+41*(32*b)+(11900*(b+1)^4+32*b*
      (22+4*(32*b)+13*b+b*(2*(96+4*(32*b)+44*(3*(32*b)+(b+7)))))))
    · unfold levelPrice motionTime
      rw [two_mul (96+_+_)]
      have := small (b+7)
      gcongr
    · ring_nf; omega

theorem polynomial (b : ℕ) : roundTime b ≤ 700000029*(b+1)^70 := by
  calc
    _ = 2000*b^66*(29+41*(32*Nat.clog 2 b)+extraBound b)+29 := by
      unfold roundTime searchTime
      ring
    _ ≤ 2000*(b+1)^66*(350000*(b+1)^4)+29*(b+1)^70 := by
      exact Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ b) 66))
          (update_bound b)) (Nat.le_mul_of_pos_right _ (by positivity))
    _ = _ := by
      rw [show 70 = 66+4 by decide,pow_add]
      generalize (b+1)^66 = x
      generalize (b+1)^4 = y
      ring

end
end MatrixDiscrepancy.Algorithm.Input
