import Algorithms.Laplacian.Elimination.Theory.Incidence.Bins

/-! Finite expectation on complete machine inputs. Each branch has the
product of the pivot and batch bin volumes (Pool.uniform, Quantile.Machine.law).
No restriction is placed on initial scratch contents. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
variable {n M q : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}

def tail (w : Supply (n+1) M) {v : Fin (q+1) → Fin (n+1)} (hq : q+1 ≤ n+1)
    (le : a.edges.length ≤ M) (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) :=
  follow w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t) (step_size le (v i) t)

theorem unroll (w : Supply (n+1) M) (v : Fin (q+1) → Fin (n+1)) (hq : q+1 ≤ n+1)
    (le : a.edges.length ≤ M) :
    follow w v hq a le = tail w (v := v) hq le (slot w hq) (pairs w (v (slot w hq)) le) := by
  rw [follow]; rfl

theorem follow_congr (w w' : Supply (n+1) M) (hq : q ≤ n+1) (le : a.edges.length ≤ M)
    (h : ∀ j : Fin (n+1), j.val < q → w.pick j = w'.pick j)
    (rows : ∀ j, w.u (v j) = w'.u (v j) ∧ w.v (v j) = w'.v (v j)) :
    follow w v hq a le = follow w' v hq a le := by
  induction q generalizing a with
  | zero => rfl
  | succ q ih =>
    have eq : slot w hq = slot w' hq := by
      apply Fin.ext
      exact congrArg (fun u : Ticket => Pool.index (q+1) u.val) (h ⟨q,hq⟩ (Nat.lt_succ_self q))
    let i := slot w' hq
    have same : pairs w (v i) le = pairs w' (v i) le := by
      let pick (u y : Fin M → Ticket) : Tape (degree a.edges (v i)) :=
        (request a.edges (v i) (fun j => (u (j.castLE (fits _ le))).val)
          (fun j => (y (j.castLE (fits _ le))).val)
          (fun _ => (u _).property) (fun _ => (y _).property)).input.pairs
      exact congrArg₂ pick (rows i).1 (rows i).2
    rw [unroll,unroll,eq,same,tail,tail]
    exact ih _ _ (fun j hj => h j (by omega)) (fun j => rows (Pool.remove i j))

variable (B : Bins)

theorem follow_prepend (w : Supply (n+1) M) {v : Fin (q+1) → Fin (n+1)}
    (inj : Function.Injective v) (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M)
    (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) :
    follow (prepend (a := a) B w hq i (v i) t) v hq a le =
      follow w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t)
        (step_size le (v i) t) := by
  rw [unroll,slot_prepend,pairs_prepend,tail]
  apply follow_congr
  · intro j hj
    have ne : j ≠ ⟨q,hq⟩ := fun he => hj.ne (congrArg Fin.val he)
    exact Function.update_of_ne ne _ _
  intro j
  have ne := mt (@inj (Pool.remove i j) i) (Pool.remove_ne i j)
  exact ⟨Function.update_of_ne ne _ _,Function.update_of_ne ne _ _⟩

/-- The finite distribution puts the corresponding bin mass on each
representative. The dependent tape length is the degree at this branch. -/
def average : {q : ℕ} → (Fin q → Fin (n+1)) → q ≤ n+1 →
    (a : Store (n+1)) → a.edges.length ≤ M → (Supply (n+1) M → ℝ) → ℝ
  | 0, _, _, _, _, f => f blank
  | q+1, v, hq, a, le, f =>
    (∑ i, ∑ t, prob (weights a.edges (v i)) t *
      average (v ∘ Pool.remove i) (Nat.le_of_succ_le hq)
        (a.step (v i) t) (step_size le (v i) t)
        (fun w => f (prepend (a := a) B w hq i (v i) t))) / (q+1:ℕ)

theorem erase_pool {v : Fin (q+1) → Fin (n+1)} (inj : Function.Injective v) (i : Fin (q+1)) :
    (univ.image v).erase (v i) = univ.image (v ∘ Pool.remove i) := by
  ext k
  rw [Pool.erase i inj (V := univ.image v) (fun k => by simp)]
  simp

theorem follow_path (w : Supply (n+1) M) (inj : Function.Injective v) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) : Path (univ.image v) a (follow w v hq a le) := by
  induction q generalizing a with
  | zero =>
    rw [show univ.image v = ∅ by ext; simp]
    exact .stop a
  | succ q ih =>
    let i := slot w hq
    let k := v i
    let t := pairs w k le
    rw [follow]
    refine .step (k := k) (mem_image.mpr ⟨i,mem_univ _,rfl⟩) t ?_
    rw [show (univ.image v).erase k = _ from erase_pool inj i]
    exact ih (inj.comp (Pool.remove_inj i)) _ (step_size le k t)

theorem outcome_path {m r : ℕ} (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) :
    Path (Elim.active n) (Elim.setup G d pos r hr) (outcome G d pos hr w) :=
  follow_path w (Fin.succ_injective n) (Nat.le_succ n)
    (split_size (Schur.grounded G d (fun i => (pos i).le)) r hr)

theorem average_le (inj : Function.Injective v) (hq : q ≤ n+1) (le : a.edges.length ≤ M)
    (f : Supply (n+1) M → ℝ) (g : Store (n+1) → ℝ)
    (bound : ∀ w, f w ≤ g (follow w v hq a le)) :
    average B v hq a le f ≤ Elim.run (univ.image v) a g := by
  induction q generalizing a f with
  | zero =>
    rw [show univ.image v = ∅ by ext; simp,run_empty]
    exact bound blank
  | succ q ih =>
    have ne : (univ.image v).Nonempty := ⟨v 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    rw [average,unfold_run ne,card_image_of_injective _ inj,card_univ,Fintype.card_fin,
      sum_image (inj.injOn)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
      (prob_nonneg _ (weights_pos _ _) _)
    rw [erase_pool inj]
    apply ih (inj.comp (Pool.remove_inj i))
    intro w
    simpa only [follow_prepend B w inj] using bound (prepend (a := a) B w hq i (v i) t)

variable {m r : ℕ}

theorem average_neg (hq : q ≤ n+1) (le : a.edges.length ≤ M) (f : Supply (n+1) M → ℝ) :
    average B v hq a le (fun w => - f w) = - average B v hq a le f := by
  induction q generalizing a f with
  | zero => rfl
  | succ q ih =>
    rw [average,average,← neg_div,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    rw [← mul_neg]
    congr 1
    apply ih

theorem average_eq (inj : Function.Injective v) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) (g : Store (n+1) → ℝ) :
    average B v hq a le (fun w => g (follow w v hq a le)) = Elim.run (univ.image v) a g := by
  refine le_antisymm (average_le B inj hq le _ g (fun _ => le_rfl)) ?_
  have h := average_le B inj hq le (fun w => -(g (follow w v hq a le)))
    (fun z => 0 + (-1) * g z) (by simp)
  rw [average_neg,affine] at h
  simpa using h

variable (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

def trial (f : Supply (n+1) ((m+n)*r) → ℝ) :=
  average B Fin.succ (Nat.le_succ n) (Elim.setup G d pos r hr)
    (split_size (GraphAlgorithms.Schur.grounded G d (fun i => (pos i).le)) r hr) f

/-- Equality of all terminal statistics, including the constant 1. -/
theorem trial_law (g : Store (n+1) → ℝ) :
    trial B G d pos hr (fun w => g (outcome G d pos hr w)) =
      Elim.run (Elim.active n) (Elim.setup G d pos r hr) g :=
  average_eq B (Fin.succ_injective n) _ _ g

end
end GraphAlgorithms.Elim.Incidence
