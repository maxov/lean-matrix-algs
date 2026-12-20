import MatrixAlgorithms.Banked.Vector

namespace RealRAM
noncomputable section

/-- Nonempty input. Re-reading the first cell avoids a special loop offset. -/
def extremum (op : Bin) (a out : BankId) : Extended 0 :=
  .seq (.store out (.lit 0) (.load a (.lit 0)))
    (.forRange (header 0) (.store out (.lit 0) (op.expr (.load out (.lit 0)) (.load a idx))))

theorem extremum_spec {n : ℕ} (s : Memory) (a out : BankId) (x : Vec (n+1))
    (hn : s.nat 0 0 = n+1) (ne : a ≠ out) (hx : Holds a x s)
    (op : Bin) (R : ℝ → ℝ → Prop)
    (pick : ∀ u v, op.op u v = u ∨ op.op u v = v)
    (right : ∀ u v, R v (op.op u v))
    (keep : ∀ w u v, R w u → R w (op.op u v)) :
    Hoare (extremum op a out) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 ∈ Set.range x ∧ ∀ j, R (x j) (t.scalar out 0))
      (4 + (3 + (n+1) * 10)) := by
  let I : ℕ → Assertion := fun k t => ScalarFrame out s t ∧ t.scalar out 0 ∈ Set.range x ∧
    ∀ j : Fin (n+1), j.val < k → R (x j) (t.scalar out 0)
  have init : Hoare (ext := true) (.store out (.lit 0) (.load a (.lit 0))) (· = s) (I 0) 4 := by
    rintro t ht; subst t
    refine ⟨⟨(ScalarFrame.refl out s).write 0 (s.scalar a 0), ?_, fun j hj => by omega⟩, le_rfl⟩
    refine ⟨0, ?_⟩
    change x 0 = (s.write out 0 (s.scalar a 0)).scalar out 0
    rw [read_write, ite_eq_left rfl]
    exact (hx 0).symm
  apply init.seq
  let e := op.expr (.load out (.lit 0)) (.load a idx)
  have step (k : ℕ) (hk : k < n+1) :
      Hoare (ext := true) (.store out (.lit 0) e) (I k) (I (k+1)) 8 (RealRAM.push k emptyEnv) := by
    intro t ht
    let i : Fin (n+1) := ⟨k,hk⟩
    have he : e.read (RealRAM.push k emptyEnv) t = op.op (t.scalar out 0) (x i) := by
      unfold e
      rw [Bin.eval]
      exact congrArg (op.op (t.scalar out 0)) (ht.1.keep ne hx i)
    refine ⟨?_, ?_⟩
    · change I (k+1) (t.write out 0 (e.read (RealRAM.push k emptyEnv) t))
      refine ⟨ht.1.write _ _, ?_⟩
      rw [read_write, ite_eq_left rfl, he]
      constructor
      · rcases pick (t.scalar out 0) (x i) with h|h
        · rw [h]; exact ht.2.1
        · rw [h]; exact ⟨i, rfl⟩
      intro j hj
      by_cases h : j.val = k
      · rw [show j = i from Fin.ext h]
        apply right
      · exact keep _ _ _ (ht.2.2 j (by omega))
    · change 1 + e.cost + 1 ≤ 8
      unfold e
      cases op <;> simp [Bin.expr, ScalarExpr.cost, NatExpr.cost, idx]
  apply (Hoare.loop_const (header 0) (n+1) I 8 (P := I 0)
    (fun t h => ⟨show t.nat 0 0 = _ by rw [h.1.nat, hn], h⟩) step).post
  exact fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j j.isLt⟩

theorem maximum_spec {n : ℕ} (s : Memory) (a out : BankId) (x : Vec (n+1))
    (hn : s.nat 0 0 = n+1) (ne : a ≠ out) (hx : Holds a x s) :
    Hoare (extremum .max a out) (· = s)
      (fun t => ScalarFrame out s t ∧ IsGreatest (Set.range x) (t.scalar out 0))
      (4 + (3 + (n+1) * 10)) := by
  apply (extremum_spec s a out x hn ne hx .max (· ≤ ·) max_choice
    le_max_right (fun _ _ _ h => h.trans (le_max_left _ _))).post
  rintro t ⟨f, h, g⟩
  refine ⟨f, h, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact g i

theorem minimum_spec {n : ℕ} (s : Memory) (a out : BankId) (x : Vec (n+1))
    (hn : s.nat 0 0 = n+1) (ne : a ≠ out) (hx : Holds a x s) :
    Hoare (extremum .min a out) (· = s)
      (fun t => ScalarFrame out s t ∧ IsLeast (Set.range x) (t.scalar out 0))
      (4 + (3 + (n+1) * 10)) := by
  apply (extremum_spec s a out x hn ne hx .min (· ≥ ·) min_choice
    min_le_right (fun _ _ _ h => (min_le_left _ _).trans h)).post
  rintro t ⟨f, h, g⟩
  refine ⟨f, h, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact g i

end
end RealRAM
