import RealRAM.Rules

namespace RealRAM
variable {depth : ℕ}

/-- A guarded loop can have a loose fuel limit but a much smaller logical
countdown. The ranking function lives only in the proof. At most one
extra stop test is charged after the final iteration. -/
theorem Hoare.countdown {p : Extended depth} {P : Assertion} {e : Env depth} (fuel : NatExpr depth true) (test : Test depth true)
    (r cost : ℕ) (I : ℕ → Assertion)
    (init : ∀ s, P s → r ≤ fuel.read e s ∧ I r s)
    (stop : ∀ j s, I j s → (test.read e s = true ↔ j = 0))
    (step : ∀ j, Hoare p (I (j+1)) (I j) cost e) :
    Hoare (.guardedLoop fuel test p) P (I 0)
      (fuel.cost + 1 + (test.cost + 1 + r * (test.cost + 1 + (cost + 2)))) e := by
  let go := guarded (test.eval e) (p.run e)
  have aux (j k : ℕ) (s : Memory) (le : j ≤ k) (h : I j s) :
      I 0 (go k s).1 ∧ (go k s).usage.steps ≤ test.cost + 1 + j * (test.cost + 1 + (cost + 2)) := by
    induction j generalizing k s with
    | zero =>
      cases k with
      | zero => exact ⟨h, Nat.zero_le _⟩
      | succ k => simp [go, guarded, Test.eval, Usage.append, (stop 0 s h).mpr rfl, h]
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        have run := mt (stop _ s h).mp (Nat.succ_ne_zero _)
        obtain ⟨h',ht⟩ := step j s h
        obtain ⟨last,hc⟩ := ih k _ (by omega) h'
        simp only [go, guarded, Test.eval, Usage.append, run, Bool.false_eq_true, ite_false, Nat.succ_mul]
        unfold go Test.eval at hc
        exact ⟨last,by omega⟩
  intro s hs
  obtain ⟨le,h⟩ := init s hs
  simp only [Code.run, NatExpr.eval, Test.eval, Usage.append, add_le_add_iff_left]
  exact aux _ _ _ le h

end RealRAM
