import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Path

namespace GraphAlgorithms.Elim.Incidence.Discrete
open RAMLib.Random Finset
noncomputable section
variable {N q R l M : ℕ} [NeZero R] (v : Fin (q+1) → Fin N) (a : Store N) (f : Result N → ℝ)

def branch (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) (x : ℕ → Fin R) :=
  f (charge a (v i) t (path x (v ∘ Pool.remove i) (a.step (v i) t)))

def after (i : Fin (q+1)) (x : ℕ → Fin R) :=
  branch v a f i (row x a (v i)) x

theorem split_pivot (hq : q+1 ≤ N) (hl : N ≤ l) :
    expectation l (fun x : ℕ → Fin R => f (path x v a)) =
      RAMLib.Random.mean (fun z : Fin R => expectation l (after (R := R) v a f (pivot q z))) := by
  have h := draw_one (α := Fin R) (j := q) (l := l) (by omega)
    (fun z => after v a f (pivot q z)) (by
      intro z x y agree
      let i := pivot q z
      have eq : row x a (v i) = row y a (v i) :=
        row_eq _ (fun j low _ => agree _ (by unfold offset at low; omega))
      unfold after branch
      rw [eq,future (y := y) (fun j hj => agree j (by omega))
        (fun j hj => agree j (by unfold offset at hj; omega))])
  simpa only [path,after,branch] using h

theorem split_batch (hq : q+1 ≤ N) (i : Fin (q+1))
    (fit : offset a + 2*degree a.edges (v i) ≤ l) :
    expectation l (after (R := R) v a f i) =
      RAMLib.Random.mean (fun z : Fin (degree a.edges (v i)) → Pair R =>
        expectation l (branch (R := R) v a f i (choices a (v i) z))) := by
  refine draw_pairs fit (fun z => branch v a f i (choices a (v i) z)) ?_
  intro z x y eq
  unfold branch
  rw [future (y := y) (fun j hj => eq j (.inl (by unfold offset; omega)))
    (fun j hj => eq j (.inr (by unfold offset Store.step at *; dsimp at hj; omega)))]

omit [NeZero R] in
theorem exp_bounds {α : Type} [Fintype α] [Inhabited α]
    (g : (ℕ → α) → ℝ) (lo : ∀ x, 0 ≤ g x) (hi : ∀ x, g x ≤ 1) :
    0 ≤ expectation l g ∧ expectation l g ≤ 1 := by
  exact ⟨(expectation_const (α := α) l 0).ge.trans (expectation_mono lo),
    (expectation_mono hi).trans (expectation_const _ _).le⟩

theorem round_bound (hq : q+1 ≤ N) (le : a.edges.length ≤ M)
    (fit : offset a + 2*M ≤ l) (lo : ∀ z, 0 ≤ f z) (hi : ∀ z, f z ≤ 1) :
    expectation l (fun x : ℕ → Fin R => f (path x v a)) ≤
      (∑ i, ∑ t, prob (weights a.edges (v i)) t *
        expectation l (branch (R := R) v a f i t)) / (q+1:ℕ) + expense N M R := by
  have pos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne _)
  let A (i : Fin (q+1)) := expectation l (after (R := R) v a f i)
  have ha (i) : 0 ≤ A i ∧ A i ≤ 1 :=
    exp_bounds _ (fun _ => lo _) (fun _ => hi _)
  rw [split_pivot v a f hq (by unfold offset at fit; omega)]
  refine ((pivot_law q pos).test A (fun i => (ha i).1) (fun i => (ha i).2)).trans ?_
  let F (i : Fin (q+1)) (t) := expectation l (branch (R := R) v a f i t)
  let E := (M:ℝ) * (M * (2/(R:ℝ)) + M * (2/(R:ℝ)))
  have one (i : Fin (q+1)) : A i ≤ (∑ t, prob (weights a.edges (v i)) t * F i t) + E := by
    have d := fits (v i) le
    have hf (t) : 0 ≤ F i t ∧ F i t ≤ 1 :=
      exp_bounds _ (fun _ => lo _) (fun _ => hi _)
    unfold A
    rw [split_batch v a f hq i (by omega)]
    refine ((batch_law _ (weights_pos a.edges (v i)) pos).test (F i)
      (fun t => (hf t).1) (fun t => (hf t).2)).trans (add_le_add le_rfl ?_)
    unfold E
    gcongr
  have e := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  rw [← mul_sum,one_div,inv_mul_eq_div]
  refine (add_le_add (div_le_div_of_nonneg_right e (by positivity)) le_rfl).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  unfold E expense
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hq)
    (by positivity : 0 ≤ 2/(R:ℝ))
  linarith

end
end GraphAlgorithms.Elim.Incidence.Discrete
