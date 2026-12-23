/-
  Construct the data shared by both branches of the priced walk lemma.
  The graph is an edge list, the rate system uses a weighted adjacency
  matrix and the energy argument uses the incidence identity.
-/
import Applications.Cut.Uniform.Network.Theory.Rates
import Applications.Cut.Uniform.Network.Theory.Ground

namespace UniformCut.RateGlue
open Std Lean.Grind CutCertificate Ground

variable {R V E : Type} [Field R] [DecidableEq V]

private theorem reweight (es : List E) (src dst : E → V) (a : E → R) (h : V → R) :
    adj es src dst (fun e => a e * (h (src e) + h (dst e))) =
      fun i j => adj es src dst a i j * (h i + h j) := by
  funext i j
  unfold adj
  rw [CommRing.mul_comm _ (h i + h j), ← total_scale]
  apply congrArg (total es)
  funext e
  have shift (u v : V) :
      delta i u * delta j v * (h u + h v) = delta i u * delta j v * (h i + h j) := by
    unfold delta
    split <;> split <;> grind
  have h₁ := congrArg (fun t => a e * t) (shift (src e) (dst e))
  have h₂ := congrArg (fun t => a e * t) (shift (dst e) (src e))
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem endpoint_mass (vs : List V) (es : List E) (src dst : E → V)
    (lam : E → R) (alpha : V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (unit : total es lam = 1) (price : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i) :
    total vs alpha = 1 := by
  have inc := incidence_of_adj vs es src dst lam lam alpha alpha
    (fun i => alpha i + Rates.lap vs (adj es src dst lam) alpha i) nd allV price (fun _ => rfl)
  have hp := inc.price (fun _ => 1)
  have p : (fun e => lam e * (1+1)) = fun e => 2 * lam e := by funext e; grind
  rw [p, total_scale, unit] at hp
  simp only [Semiring.mul_one] at hp
  grind

omit [DecidableEq V] in
private theorem positive_total (xs : List E) (f : E → R) (h : ∀ i, 0 ≤ f i)
    (e : E) (mem : e ∈ xs) (he : 0 < f e) : 0 < total xs f :=
  Preorder.lt_of_lt_of_le he (term_le_total xs f h e mem)

private theorem entry_terms (src dst : E → V) (a : E → R)
    (ha : ∀ e, 0 < a e) (i j : V) (e : E) :
    0 ≤ a e * (delta i (src e) * delta j (dst e) + delta i (dst e) * delta j (src e)) := by
  apply OrderedRing.mul_nonneg (Preorder.le_of_lt (ha e))
  unfold delta
  split <;> split <;> split <;> split <;> grind

theorem matrix_nonneg (es : List E) (src dst : E → V) (a : E → R)
    (ha : ∀ e, 0 < a e) (i j : V) : 0 ≤ adj es src dst a i j :=
  total_nonneg es _ (entry_terms src dst a ha i j)

theorem edge_positive (es : List E) (src dst : E → V) (a : E → R)
    (ha : ∀ e, 0 < a e) (e : E) (mem : e ∈ es) : 0 < adj es src dst a (src e) (dst e) := by
  apply positive_total es _ (entry_terms src dst a ha (src e) (dst e)) e mem
  apply OrderedRing.mul_pos (ha e)
  unfold delta
  rw [ite_eq_left rfl, ite_eq_left rfl]
  split <;> split <;> grind

private theorem endpoint_positive (vs : List V) (es : List E) (src dst : E → V)
    (lam : E → R) (allV : ∀ i, i ∈ vs) (hp : ∀ e, 0 < lam e)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i)) (i : V) :
    0 < total vs (adj es src dst lam i) := by
  obtain ⟨e, he, hor⟩ := incident i
  have gt := edge_positive es src dst lam hp e he
  have hn := matrix_nonneg es src dst lam hp i
  rcases hor with hs | hd
  · subst i
    exact positive_total vs _ hn _ (allV _) gt
  · subst i
    rw [adj_sym] at gt
    exact positive_total vs _ hn _ (allV _) gt

/-- From positive capacities and prices to a single admissible walk.
    Enough rounds means 2^(2^k) ≥ n. -/
theorem build (vs : List V) (es : List E) (src dst : E → V) (c lam : E → R)
    (ell : R) (k : Nat) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hc : ∀ e, 0 < c e) (hl : ∀ e, 0 < lam e) (unit : total es lam = 1)
    (hell : 0 < ell)
    (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (roots : ∀ x : R, 0 ≤ x → ∃ y : R, 0 ≤ y ∧ y*y = x)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i)) :
    ∃ (w : E → R) (h alpha beta : V → R),
    (∀ e, 0 < w e) ∧ (∀ i, 0 < h i) ∧ (∀ i, 0 ≤ beta i) ∧
    total vs h ≤ 2 ∧ (∀ i, alpha i ≤ 2 * beta i) ∧
    Ground.Incidence vs es src dst w lam h alpha beta ∧
    (∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e) := by
  let alpha := fun i => (2:R)⁻¹ * total vs (adj es src dst lam i)
  let a := fun e => (ell * lam e)⁻¹ * (c e * c e)
  have two : (0:R) < 2 := by grind
  have alpha_pos : ∀ i, 0 < alpha i := fun i =>
    OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr two)
      (endpoint_positive vs es src dst lam allV hl incident i)
  have price : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i := by
    intro i
    unfold alpha
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt two), Semiring.one_mul]
  have mass := endpoint_mass vs es src dst lam alpha nd allV unit price
  have apos : ∀ e, 0 < a e := fun e =>
    OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos hell (hl e)))
      (OrderedRing.mul_pos (hc e) (hc e))
  obtain ⟨h, hh, _, bound, small⟩ := Rates.exists_rates vs (adj es src dst a) alpha k allV nd
    (adj_sym es src dst a) (matrix_nonneg es src dst a apos) alpha_pos mass roots enough
  let w := fun e => a e * (h (src e) + h (dst e))
  let beta := fun i => h i + Rates.lap vs (adj es src dst w) h i
  have upper : ∀ i, alpha i ≤ 2 * beta i := by
    unfold beta w
    rw [reweight]
    exact bound
  have bp : ∀ i, 0 ≤ beta i := by
    intro i
    have := upper i
    have := alpha_pos i
    grind
  have wp : ∀ e, 0 < w e := by
    intro e
    apply OrderedRing.mul_pos (apos e)
    have := hh (src e)
    have := hh (dst e)
    grind
  refine ⟨w, h, alpha, beta, wp, hh, bp, small, upper,
    incidence_of_adj vs es src dst w lam h alpha beta nd allV price (fun _ => rfl), ?_⟩
  intro e
  unfold w a
  have hp := OrderedRing.mul_pos hell (hl e)
  rw [← Semiring.mul_assoc (ell * lam e), ← Semiring.mul_assoc (ell * lam e),
    Field.mul_inv_cancel (Preorder.ne_of_gt hp), Semiring.one_mul]

end UniformCut.RateGlue
