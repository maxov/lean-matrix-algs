module

public import Algorithms.Solvers.Ellipsoid.Theory.Optimize
public import Algorithms.Solvers.Ellipsoid.Theory.Complete
public import Algorithms.Solvers.Ellipsoid.Theory.Size
import Mathlib.Tactic.Linarith

/-! Objective cuts inherit the ordinary feasibility guarantee for
every superlevel set. No objective threshold or feasible seed is
provided to the algorithm. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d b N : ℕ} {p : Fin d → ℚ} {oracle : Oracle d} {R : ℚ} {t ρ : ℝ}
    {best : Option (Fin d → ℚ)} {v : Fin d → ℝ} {e : State d}

private def Meets (p : Fin d → ℚ) (t : ℝ) (best : Option (Fin d → ℚ)) :=
  ∃ c, best = some c ∧ t ≤ embed p ⬝ᵥ embed c

private theorem improve_meets (c : Fin d → ℚ)
    (ok : Meets p t best ∨ t ≤ embed p ⬝ᵥ embed c) : Meets p t (improve p best c) := by
  cases best with
  | none =>
    exact ⟨c,rfl,ok.resolve_left (by simp [Meets])⟩
  | some y =>
    have prev : t ≤ embed p ⬝ᵥ embed y ∨ t ≤ embed p ⬝ᵥ embed c := by
      simpa [Meets] using ok
    simp only [improve]
    split
    next h =>
      have le := Rat.cast_le (K := ℝ) |>.mpr h.le
      rw [embed_dot,embed_dot] at le
      exact ⟨c,rfl,prev.elim (fun v => v.trans le) id⟩
    next h =>
      have le := Rat.cast_le (K := ℝ) |>.mpr (le_of_not_gt h)
      rw [embed_dot,embed_dot] at le
      exact ⟨y,rfl,prev.elim id (fun v => v.trans le)⟩

private theorem keeps (e : State d) (N : ℕ) (h : Meets p t best) :
    Meets p t (optimizeFrom oracle p N e best) := by
  induction N generalizing e best with
  | zero => exact h
  | succ n ih =>
    rw [optimizeFrom]
    split
    · exact ih _ h
    · exact ih _ (improve_meets _ (.inl h))

private noncomputable def threshold (oracle : Oracle d) (p : Fin d → ℚ) (t : ℝ) : Oracle d :=
  fun c => match oracle c with
    | some a => some a
    | none => if t ≤ embed p ⬝ᵥ embed c then none else some (-p)

private theorem threshold_separates {K : (Fin d → ℝ) → Prop} (sep : Separates oracle K) :
    Separates (threshold oracle p t) (fun x => K x ∧ t ≤ embed p ⬝ᵥ x) := by
  intro c a h x hx
  unfold threshold at h
  split at h
  next b hb =>
    cases h
    exact sep _ _ hb _ hx.1
  next =>
    split at h
    · contradiction
    next low =>
      cases h
      have gt : embed p ⬝ᵥ embed c < embed p ⬝ᵥ x := (lt_of_not_ge low).trans_le hx.2
      constructor
      · intro zero
        have eq := neg_eq_zero.mp zero
        simp [eq,embed,dotProduct] at gt
      · have eq : embed (-p) = -embed p := by ext; simp [embed]
        rw [eq,neg_dotProduct,dotProduct_sub]
        linarith

private theorem threshold_meets {z : Fin d → ℚ}
    (hit : run (threshold oracle p t) N e = some z) :
    Meets p t (optimizeFrom oracle p N e best) := by
  induction N generalizing e best with
  | zero => simp [run] at hit
  | succ n ih =>
    rw [run] at hit
    rw [optimizeFrom]
    cases cut : oracle e.center with
    | some a =>
      apply ih
      simpa only [threshold,cut] using hit
    | none =>
      by_cases wins : t ≤ embed p ⬝ᵥ embed e.center
      · exact keeps _ _ (improve_meets _ (.inr wins))
      · apply ih
        simpa only [threshold,cut,ite_eq_right wins] using hit

/-- Enough thickness in a superlevel set forces a returned point at
least as good as its threshold. The set may be nonconvex. -/
theorem optimize_robust {K : (Fin d → ℝ) → Prop} (hd : 0 < d)
    (pos : 0 < R) (rp : 0 < ρ) (scale : (R:ℝ) ≤ 2^b * ρ)
    (sep : Separates oracle K) (p : Fin d → ℚ)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 →
      K x ∧ x ⬝ᵥ x ≤ (R:ℝ)^2 ∧ t ≤ embed p ⬝ᵥ x) :
    ∃ c, optimize oracle p R (iterations d b) = some c ∧ t ≤ embed p ⬝ᵥ embed c := by
  obtain ⟨z,hit⟩ := solve_complete hd pos rp scale
    (threshold_separates (p := p) (t := t) sep) (v := v)
    (fun x hx => ⟨⟨(inside x hx).1,(inside x hx).2.2⟩,(inside x hx).2.1⟩)
  exact threshold_meets (best := none) hit

private theorem size_from {c : Fin d → ℚ} {n : ℕ}
    (h : e.Bounded R n) (ok : optimizeFrom oracle p N e best = some c) :
    best = some c ∨ ∃ k, n ≤ k ∧ k < n+N ∧ ∀ i, Bounded R d k (c i) := by
  induction N generalizing n e best with
  | zero => exact Or.inl ok
  | succ m ih =>
    have follow {a : Fin d → ℚ} {z : Option (Fin d → ℚ)}
        (run : optimizeFrom oracle p m (e.step a) z = some c)
        (keep : z = some c → best = some c ∨ e.center = c) :
        best = some c ∨ ∃ k, n ≤ k ∧ k < n+(m+1) ∧ ∀ i, Bounded R d k (c i) := by
      rcases ih (h.step a) run with prev | ⟨k,lo,hi,hk⟩
      · rcases keep prev with prev | eq
        · exact Or.inl prev
        · subst c
          exact Or.inr ⟨n,le_rfl,by omega,h.1⟩
      · exact Or.inr ⟨k,by omega,by omega,hk⟩
    rw [optimizeFrom] at ok
    split at ok
    · exact follow ok Or.inl
    · apply follow ok
      cases best <;> simp [improve]
      split <;> simp_all

theorem optimize_bounded {c : Fin d → ℚ} (ok : optimize oracle p R N = some c) :
    ∃ k < N, ∀ i, Bounded R d k (c i) := by
  simpa using size_from (initial_bounded d R) ok

end MatrixAlgorithms.Ellipsoid
