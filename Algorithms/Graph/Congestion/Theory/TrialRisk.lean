import Algorithms.Graph.Congestion.Theory.Trial

/-! At one depth the sum of the child cardinalities is bounded by
the parent's. This pays for the adaptive union bound. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  {G : Network V E} {ps : List (V → V)} {b c n : ℕ} {A R B : Finset V}

private theorem assemble_bound (g : G.Input b) (nz : G.weight (last id ps) A ≠ 0) (x : Draw V b c)
    (eq : R = G.sample ps b c A x) (trimEq : B = G.trim ps b A R)
    (cm : G.CutMatchingAt (last id ps) A R (conductance b) (gameRounds b c) 2)
    (tr : G.Trimmed (last id ps) A R B (conductance b) (1/(4*2)))
    (child : ∀ U, U ⊆ A → (G.induced A).incident U = (G.induced A).incident B →
      G.reduced (last id ps) A U 2 → risk (G.passes ps b c n U) ≤ n * (U.card : ℝ) * (1/2^c)) :
    risk (fun t => G.passes ps b c (n+1) A (Fin.cons x t)) ≤ n * (A.card : ℝ) * (1/2^c) := by
  classical
  let P := last id ps
  obtain ⟨hp,sm,_⟩ := parameters g.pos c
  have time : (2:ℝ) ≤ gameRounds b c := by exact_mod_cast gameRounds_ge g.pos c
  obtain ⟨shrink,rest⟩ := cm.progress time tr hp sm (by norm_num)
  have l := child B tr.subset rfl shrink
  have act (t : Fin n → Draw V b c) :
      G.trial ps b c (n+1) A (Fin.cons x t) =
        G.assemble P A B (fun U => G.trial ps b c n U t) := by
    rw [trial_cons nz,trimEq,eq]
  by_cases red : G.reduced P A (A \ B) 2
  · have r := child (A \ B) sdiff_subset (G.incident_sdiff A B) red
    apply le_trans _ (le_trans (add_le_add l r) _)
    · apply risk_join
      intro t lt rt
      unfold passes
      rw [act,assemble,ite_eq_left red]
      exact .both nz cm tr shrink red lt rt
    have count : (B.card : ℝ) + (A \ B).card = A.card := by
      exact_mod_cast (by rw [card_sdiff_of_subset tr.subset]; have := card_le_card tr.subset; omega :
        B.card + (A \ B).card = A.card)
    rw [← add_mul,← mul_add,count]
  apply le_trans _ (l.trans _)
  · apply risk_mono
    intro t lt
    unfold passes
    rw [act,assemble,ite_eq_right red]
    exact .finish nz cm tr shrink (rest.resolve_left red) lt
  gcongr
  exact tr.subset

variable {i : ℕ}

theorem Input.trial (g : G.Input b) (c : ℕ) (count : i+n = depth b)
    (reach : G.Reach (last id ps) A i (conductance b))
    (size : (1-1/(36*2))^n * G.weight (last id ps) A < 1) :
    risk (G.passes ps b c n A) ≤ n*(A.card : ℝ)*(1/2^c) := by
  classical
  let P := last id ps
  induction n generalizing i A with
  | zero =>
    rw [pow_zero,one_mul] at size
    have z := (G.weight_gap g.unit _ _).resolve_right size.not_ge
    rw [risk_zero (fun t => show G.passes ps b c 0 A t from Cluster.zero z)]
    simp
  | succ n ih =>
    by_cases z : G.weight P A = 0
    · have all (t : Fin (n+1) → Draw V b c) : G.passes ps b c (n+1) A t := by
        unfold passes
        rw [Network.trial,ite_eq_left z]
        exact .zero z
      rw [risk_zero all]
      positivity
    have pos := lt_of_le_of_ne (G.weight_nonneg P A) (Ne.symm z)
    have one : 1 ≤ (A.card : ℝ) := by
      have ne : A ≠ ∅ := by intro e; simp [e,weight] at pos
      exact_mod_cast (card_pos.mpr (ne_empty_iff_nonempty.mp ne))
    have le : i ≤ depth b := by omega
    obtain ⟨hp,_,room,_⟩ := parameters g.pos c
    have r : 96*conductance b*i ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le)
        (show 0 ≤ 192*conductance b by positivity)
      linarith
    apply le_trans (b := 1/2^c + n*(A.card : ℝ)*(1/2^c))
    · apply risk_cons (g.sample (ps := ps) pos c) _ (by positivity)
      intro x cm
      have tr := g.trim cm.subset (reach.flow r le)
      apply assemble_bound g z x rfl rfl cm tr
      intro U sub eq red
      have bd := reach.child hp.le r sub (fun S => by rw [eq]; exact tr.sends.charge hp.le S)
      apply ih (by omega : i+1+n = depth b) bd
      rw [pow_succ,mul_assoc] at size
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left red
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 1-1/(36*2)) _)) size
    push_cast
    linarith [mul_le_mul_of_nonneg_right one (by positivity : (0:ℝ) ≤ 1/2^c)]

end GraphAlgorithms.Congestion.Network
