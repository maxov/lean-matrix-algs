/-
  Joining the residual-verified rate recurrence, sweep and entropy estimate.
  This proof works on the actual computed iterate h k and checks the residuals
  of each approximate solve. The matrix P represents the exact walk for h k.
  The same row equation is used on both sides of the deterministic alternative.
-/
import Applications.Cut.Uniform.Cut.Theory.Core

namespace UniformCut.WalkChoice
open Std Lean.Grind CutCertificate Ground Voltages

variable {R V E : Type} [Field R] [DecidableEq V]

theorem adj_reweight (es : List E) (src dst : E → V)
    (a w : E → R) (h : V → R)
    (rate : ∀ e, w e = a e * (h (src e) + h (dst e))) :
    adj es src dst w = fun i j => adj es src dst a i j * (h i + h j) := by
  funext i j
  simp only [adj]
  rw [CommRing.mul_comm _ (h i + h j), ← total_scale]
  apply congrArg (total es)
  funext e
  rw [rate e]
  unfold delta
  by_cases si : i = src e <;> by_cases di : i = dst e <;>
    by_cases sj : j = src e <;> by_cases dj : j = dst e <;>
    simp only [si, di, sj, dj, ↓reduceIte] <;> grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem alpha_unit (vs : List V) (es : List E) (src dst : E → V)
    (lam : E → R) (alpha : V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (unit : total es lam = 1)
    (degree : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i) :
    total vs alpha = 1 := by
  have q := adj_sum vs es src dst lam (fun _ _ => 1) nd allV
  have per : (fun e => lam e * (1 + 1)) = fun e => 2 * lam e := by funext e; grind
  have eq : (fun i => total vs (fun j => adj es src dst lam i j * 1)) =
      fun i => 2 * alpha i := by
    funext i
    simp only [Semiring.mul_one]
    exact degree i
  rw [eq, per, total_scale, total_scale, unit] at q
  grind

/-- The rate identities and degree-normalization hypothesis suffice to derive
    all the global incidence and mass requirements used by the two branches. -/
theorem ingredients (vs : List V) (es : List E) (src dst : E → V)
    (c a w lam : E → R) (alpha : V → R) (ell : R) (k : Nat)
    (h y : Nat → V → R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (ha : ∀ e, 0 < a e) (unit : total es lam = 1)
    (degree : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i)
    (hα : ∀ i, 0 < alpha i)
    (raw : ∀ e, c e * c e = ell * lam e * a e)
    (initial : h 0 = fun _ => 1)
    (root : ∀ r, r < k → ∀ i, 0 ≤ h (r+1) i)
    (diag : ∀ r, r < k → ∀ i, y r i * h r i = Rates.sqv (h (r+1)) i)
    (err : ∀ r, r < k → ∀ i,
      -alpha i ≤ Rates.residual k r (alpha i)
        (Rates.effective vs (adj es src dst a) h y r i) ∧
      Rates.residual k r (alpha i) (Rates.effective vs (adj es src dst a) h y r i) ≤ alpha i)
    (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (rate : ∀ e, w e = a e * (h k (src e) + h k (dst e))) :
    (∀ e, 0 < w e) ∧ (∀ i, 0 < h k i) ∧ total vs (h k) ≤ 2 ∧
    (∀ e, c e * c e * (h k (src e) + h k (dst e)) = ell * lam e * w e) ∧
    ∃ beta : V → R, (∀ i, 0 ≤ beta i) ∧ (∀ i, alpha i ≤ 2*beta i) ∧
      Ground.Incidence vs es src dst w lam (h k) alpha beta := by
  have run := Rates.of_residual vs (adj es src dst a) alpha k h y hα initial root diag err
  have unit' := alpha_unit vs es src dst lam alpha nd allV unit degree
  obtain ⟨hp, _, dom, mass⟩ := Rates.result vs (adj es src dst a) alpha k h y
    allV (adj_sym es src dst a) (Network.adj_nonneg es src dst a (fun e => Preorder.le_of_lt (ha e))) hα unit' run enough
  rw [← adj_reweight es src dst a w (h k) rate] at dom
  let beta := fun i => h k i + Rates.lap vs (adj es src dst w) (h k) i
  refine ⟨?_, hp, mass, ?_, beta, ?_, dom, ?_⟩
  · intro e
    rw [rate]
    apply OrderedRing.mul_pos (ha e)
    have x := hp (src e)
    have y' := hp (dst e)
    grind
  · intro e
    rw [raw, rate]
    grind
  · intro i
    have ax := hα i
    have bx : alpha i ≤ 2*beta i := dom i
    grind
  · exact incidence_of_adj vs es src dst w lam (h k) alpha beta nd allV degree (fun _ => rfl)

variable [DecidableLE R]

/-- An arbitrary sequence of approximate solves whose observed residuals pass
    the stated checks has a corresponding exact walk for the computed rates.
    The result supplies the same Valid record as an exact trace. The kernel
    and the edge loads are constructed here, without assuming a gap. -/
theorem valid (vs : List V) (es : List E) (src dst : E → V)
    (c a w lam : E → R) (alpha : V → R) (ell : R) (k : Nat)
    (h y : Nat → V → R)
    (g : UniformCut.Graph vs es src dst) (conn : Network.Connected es src dst)
    (hc : ∀ e, 0 < c e) (ha : ∀ e, 0 < a e) (unit : total es lam = 1)
    (degree : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i)
    (hα : ∀ i, 0 < alpha i)
    (raw : ∀ e, c e * c e = ell * lam e * a e)
    (initial : h 0 = fun _ => 1)
    (root : ∀ r, r < k → ∀ i, 0 ≤ h (r+1) i)
    (diag : ∀ r, r < k → ∀ i, y r i * h r i = Rates.sqv (h (r+1)) i)
    (err : ∀ r, r < k → ∀ i,
      -alpha i ≤ Rates.residual k r (alpha i)
        (Rates.effective vs (adj es src dst a) h y r i) ∧
      Rates.residual k r (alpha i) (Rates.effective vs (adj es src dst a) h y r i) ≤ alpha i)
    (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (rate : ∀ e, w e = a e * (h k (src e) + h k (dst e))) :
    ∃ (beta : V → R) (tv load : E → R) (P : V → V → R),
      UniformCut.Valid vs es src dst ell lam load ⟨c, w, tv, h k, alpha, beta, P⟩ := by
  obtain ⟨hw, hh, mass, hrate, beta, hb, hdom, inc⟩ :=
    ingredients vs es src dst c a w lam alpha ell k h y g.ndV g.allV ha unit degree hα raw
      initial root diag err enough rate
  obtain ⟨P, mix, hP, sp⟩ := Network.exists_resolvent vs es src dst w g.ndV g.allV hw conn
  let tv := fun e => (2:R)⁻¹ * total vs (fun v => mag (P (dst e) v - P (src e) v))
  let load := fun e => (c e)⁻¹ * (w e * tv e)
  refine ⟨beta, tv, load, P, hc, hw, hh, hb, mass, hdom, inc, hrate, ?_, ?_, hP, sp, mix⟩
  · intro e
    change c e * ((c e)⁻¹ * (w e * tv e)) = _
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt (hc e)), Semiring.one_mul]
  · intro e
    change 2 * ((2:R)⁻¹ * total vs (fun v => mag (P (dst e) v - P (src e) v))) = _
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (show (2:R) ≠ 0 by grind), Semiring.one_mul]

/-- Any such valid response satisfies the priced-walk alternative. -/
theorem choice {vs : List V} {es : List E} {src dst : E → V}
    {c w lam tv load : E → R} {h alpha beta : V → R} {A ell : R}
    {L : R → R} {P : V → V → R} (g : UniformCut.Graph vs es src dst)
    (par : UniformCut.Parameters vs A ell L)
    (v : UniformCut.Valid vs es src dst ell lam load ⟨c, w, tv, h, alpha, beta, P⟩) :
    Slow.Found vs es src dst c A ∨
      (Slow.Gap vs (applyP vs P) ∧ total es (fun e => lam e * (load e * load e)) ≤ 1) := by
  rcases UniformCut.alternative g par v with cut | gap
  · exact Or.inl cut
  · exact Or.inr ⟨gap, UniformCut.priced g par v⟩

end UniformCut.WalkChoice
