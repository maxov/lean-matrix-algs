import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Round

/-! Transfer the full joint law, including the adaptive scan charge.
Use a longer stream in the proof only. A successful path touches at
most the budgeted prefix, so the machine generates just that prefix. -/
namespace GraphAlgorithms.Elim.Incidence.Discrete
open RAMLib.Random Finset
noncomputable section
variable {n q l M R m r k : ℕ} [NeZero R] {a : Store (n+1)} {v : Fin q → Fin (n+1)}

def ideal (B : Bins) (v : Fin q → Fin (n+1)) (hq : q ≤ n+1)
    (a : Store (n+1)) (le : a.edges.length ≤ M) (f : Result (n+1) → ℝ) :=
  average B v hq a le (fun w => f (follow w v hq a le,scans w v hq a le))

omit [NeZero R] in
theorem ideal_step {v : Fin (q+1) → Fin (n+1)} (B : Bins) (inj : Function.Injective v)
    (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M) (f : Result (n+1) → ℝ) :
    ideal B v hq a le f = (∑ i, ∑ t, prob (weights a.edges (v i)) t *
      ideal B (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t)
        (step_size le (v i) t) (f ∘ charge a (v i) t)) / (q+1:ℕ) := by
  unfold ideal
  rw [average]
  simp only [follow_prepend B _ inj,scans_prepend B _ inj,Function.comp_def,charge]

theorem transfer (B : Bins) (inj : Function.Injective v) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) (cap : offset a + 2*(q*M) ≤ l)
    (f : Result (n+1) → ℝ) (lo : ∀ z, 0 ≤ f z) (hi : ∀ z, f z ≤ 1) :
    expectation l (fun x : ℕ → Fin R => f (path x v a)) ≤
      ideal B v hq a le f + q * expense (n+1) M R := by
  induction q generalizing a f with
  | zero =>
    simp [path,ideal,average,follow,scans]
  | succ q ih =>
    rw [Nat.succ_mul q M] at cap
    rw [ideal_step B inj]
    refine (round_bound v a f hq le (by omega) lo hi).trans ?_
    let e := expense (n+1) M R
    let g (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) :=
      ideal B (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t)
        (step_size le (v i) t) (f ∘ charge a (v i) t)
    have h (i : Fin (q+1)) :
        ∑ t, prob (weights a.edges (v i)) t * expectation l (branch (R := R) v a f i t) ≤
          (∑ t, prob (weights a.edges (v i)) t * g i t) + q*e := by
      have d := fits (v i) le
      have hj (t : Tape (degree a.edges (v i))) :
          expectation l (branch (R := R) v a f i t) ≤ g i t + q*e :=
        ih (inj.comp (Pool.remove_inj i)) _ (step_size le (v i) t)
          (by unfold offset Store.step at *; dsimp; omega)
          (f ∘ charge a (v i) t) (fun _ => lo _) (fun _ => hi _)
      refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hj t)
        (prob_nonneg _ (weights_pos a.edges (v i)) t)).trans_eq ?_
      simp only [mul_add,sum_add_distrib,← sum_mul,prob_sum _ (weights_pos a.edges (v i)),one_mul]
    have hs := sum_le_sum (s := univ) fun i _ => h i
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    refine (add_le_add (div_le_div_of_nonneg_right hs (by positivity)) le_rfl).trans_eq ?_
    rw [add_div,mul_div_cancel_left₀ _ (by positivity),add_assoc,Nat.cast_succ,add_mul,one_mul]

def limit (n m r k : ℕ) := min ((n+1)*((m+n)*r)) (drawLimit n m r k)
def count (n m r k : ℕ) := n+1+2*limit n m r k

def run (G : Graph n m) (hr : 0 < r) (x : ℕ → Fin R) : Result (n+1) :=
  path x Fin.succ (lapStart G r hr)

def Good (G : Graph n m) (r k : ℕ) (ε : ℝ) (y : Result (n+1)) :=
  Spectral G ε y.1 ∧ y.1.draws ≤ drawLimit n m r k ∧ y.2 ≤ 3*drawLimit n m r k

omit [NeZero R] in
theorem path_cap (x : ℕ → Fin R) (v : Fin q → Fin (n+1)) (le : a.edges.length ≤ M) :
    (path x v a).1.draws ≤ a.draws + q*M := by
  induction q generalizing a with
  | zero => simp [path]
  | succ q ih =>
    let i := pivot q (x q)
    let t := row x a (v i)
    have rest := ih (v ∘ Pool.remove i) (step_size le (v i) t)
    rw [path]
    refine rest.trans ?_
    have d := fits (v i) le
    rw [Nat.succ_mul]
    simp only [Store.step]
    omega

variable (G : Graph n m) (hr : 0 < r)

omit [NeZero R] in
theorem run_cap (x : ℕ → Fin R) : (run G hr x).1.draws ≤ (n+1)*((m+n)*r) := by
  have le : (lapStart G r hr).edges.length ≤ (m+n)*r :=
    split_size (Schur.grounded G 0 (fun _ => le_rfl)) r hr
  exact (path_cap x Fin.succ le).trans ((Nat.zero_add _).le.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ n)))

theorem compact_path {s : Store (n+1)}
    (x : Fin (n+1+2*((n+1)*((m+n)*r))) → Fin R)
    (bound : (path (stream x) Fin.succ s).1.draws ≤ limit n m r k)
    (le : count n m r k ≤ n+1+2*((n+1)*((m+n)*r))) :
    path (stream x) Fin.succ s = path (stream (x ∘ Fin.castLE le)) Fin.succ s := by
  have eq (i) (h : i < count n m r k) : stream x i = stream (x ∘ Fin.castLE le) i := by
    rw [stream_at _ (h.trans_le le),stream_at _ h]; rfl
  apply same
  · intro i hi; exact eq i (by unfold count; omega)
  intro i _ h
  change i < n+1+2*(path (stream x) Fin.succ s).1.draws at h
  exact eq i (by unfold count; omega)

theorem compact (x : Fin (n+1+2*((n+1)*((m+n)*r))) → Fin R)
    (ok : (run G hr (stream x)).1.draws ≤ drawLimit n m r k)
    (le : count n m r k ≤ n+1+2*((n+1)*((m+n)*r))) :
    run G hr (stream x) = run G hr (stream (x ∘ Fin.castLE le)) := by
  exact compact_path x (le_min (run_cap G hr _) ok) le

end
end GraphAlgorithms.Elim.Incidence.Discrete
