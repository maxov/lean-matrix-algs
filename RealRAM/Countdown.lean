import RealRAM.Rules

namespace RealRAM

/-- A guarded loop can have a loose fuel limit but a much smaller logical
countdown. The ranking function lives only in the proof. At most one
extra stop test is charged after the final iteration. -/
theorem Triple.countdown {p : Cmd} {P : Assertion} {e : Env} (fuel : Addr) (test : Test)
    (r cost : ℕ) (I : ℕ → Assertion)
    (init : ∀ s, P s → r ≤ fuel.eval e s ∧ I r s)
    (stop : ∀ j s, I j s → (test.eval e s = true ↔ j = 0))
    (step : ∀ j, Triple p (I (j+1)) (I j) cost e) :
    Triple (.guardedLoop fuel test p) P (I 0)
      (fuel.cost + 1 + (test.cost + 1 + r * (test.cost + 1 + (cost + 2)))) e := by
  let go := guarded (fun m => test.eval e m) (test.cost + 1) (p.run e)
  have aux (j k : ℕ) (s : Mem) (le : j ≤ k) (h : I j s) :
      I 0 (go k s).1 ∧ (go k s).2 ≤ test.cost + 1 + j * (test.cost + 1 + (cost + 2)) := by
    induction j generalizing k s with
    | zero =>
      cases k with
      | zero => exact ⟨h, Nat.zero_le _⟩
      | succ k => simp [go, guarded, (stop 0 s h).mpr rfl, h]
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        have run := mt (stop _ s h).mp (Nat.succ_ne_zero _)
        obtain ⟨h',ht⟩ := step j s h
        obtain ⟨last,hc⟩ := ih k _ (by omega) h'
        simp only [go, guarded, run, Bool.false_eq_true, if_false, Nat.succ_mul]
        unfold go at hc
        exact ⟨last,by omega⟩
  intro s hs
  obtain ⟨le,h⟩ := init s hs
  simp only [Cmd.run, add_le_add_iff_left]
  exact aux _ _ _ le h

end RealRAM
