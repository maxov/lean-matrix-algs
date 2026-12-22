/-
  Existence of the adaptive price history at one fixed scale.
  Each price distribution is computed before invoking the response theorem.
  The next distribution uses the walk just obtained. No simultaneous choice of
  compatible walks or foreknowledge of future edge loads is assumed.
-/
import Algorithms.Cut.Uniform.Cut.Theory.Core

namespace UniformCut.Adaptive
open Std Lean.Grind CutCertificate

variable {V E R T J : Type} [Field R]

/-- Changing scores and prices off a sublist does not affect its trace. -/
theorem trace_congr {js : List J} {K : R} {ts : List T}
    {u u' p p' : T → J → R} {w : J → R}
    (h : Weights.Trace js K u p ts w)
    (hu : ∀ t, t ∈ ts → u t = u' t) (hp : ∀ t, t ∈ ts → p t = p' t) :
    Weights.Trace js K u' p' ts w := by
  induction ts generalizing w with
  | nil => trivial
  | cons t ts ih =>
    rw [Weights.Trace] at h ⊢
    rw [← hp t (List.mem_cons_self ..), ← hu t (List.mem_cons_self ..)]
    exact ⟨h.1, ih h.2 (fun i hi => hu i (List.mem_cons_of_mem t hi))
      (fun i hi => hp i (List.mem_cons_of_mem t hi))⟩

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Starting from strictly positive weights, form an admissible price vector
    by mixing a positive base distribution with the current weighted tests. -/
theorem prices (es : List E) (js : List J) (q : J → E → R) (base : E → R)
    (w : J → R) (nonempty : js ≠ []) (pos : ∀ j, 0 < w j)
    (bp : ∀ e, 0 < base e) (bu : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1) :
    ∃ (p : J → R) (lam : E → R), (∀ j, w j = total js w * p j) ∧
      (∀ e, 2*lam e = base e + total js (fun j => p j * q j e)) ∧
      (∀ e, 0 < lam e) ∧ total es lam = 1 := by
  let p := Weights.normalize js w
  have hpos := Weights.positive_sum nonempty pos
  have hne := Preorder.ne_of_gt hpos
  have pp : ∀ j, 0 ≤ p j := fun j => Preorder.le_of_lt
    (OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hpos) (pos j))
  have pu : total js p = 1 := by
    unfold p Weights.normalize
    rw [total_scale, Field.inv_mul_cancel hne]
  let lam := fun e => (2:R)⁻¹ * (base e + total js (fun j => p j * q j e))
  have formula : ∀ e, 2*lam e = base e + total js (fun j => p j * q j e) := by
    intro e
    unfold lam
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (show (2:R) ≠ 0 by grind),
      Semiring.one_mul]
  have unit := (Pricing.half_price es js q p base lam
    (fun e => Preorder.le_of_lt (bp e)) bu qp qu pp pu formula).1
  refine ⟨p, lam, ?_, formula, ?_, unit⟩
  · intro j
    unfold p Weights.normalize
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.one_mul]
  · intro e
    have mix := total_mono js (fun j => OrderedRing.mul_nonneg (pp j) (qp j e))
    rw [total_zero js _ (fun _ => rfl)] at mix
    have h := formula e
    have b := bp e
    grind

theorem positive_update (es : List E) (q : J → E → R) (l : E → R)
    (K : R) (w : J → R) (hK : 1 ≤ K)
    (pos : ∀ j, 0 < w j) (qp : ∀ j e, 0 ≤ q j e) :
    ∀ j, 0 < Weights.step K w (Pricing.score es q (fun e => Pricing.sketch (l e))) j := by
  apply Weights.weights_positive hK pos
  intro j
  have sq (e : E) : 0 ≤ Pricing.sketch (l e) := by
    have := OrderedRing.sq_nonneg (a := 2*l e+2)
    unfold Pricing.sketch
    grind
  have sum := total_mono es (fun e => OrderedRing.mul_nonneg (qp j e) (sq e))
  rw [total_zero es _ (fun _ => rfl)] at sum
  exact sum

variable [DecidableLE R] [DecidableEq V] [DecidableEq T]

/-- A single response is required only for normalized, strictly positive prices. -/
def Oracle (vs : List V) (es : List E) (src dst : E → V) (c : E → R) (A ell : R) : Prop :=
  ∀ lam : E → R, (∀ e, 0 < lam e) → total es lam = 1 →
    Slow.Found vs es src dst c A ∨
      ∃ (x : Walk V E R) (l : E → R), x.c = c ∧
        Valid vs es src dst ell lam l x ∧ (∀ e, 0 ≤ l e) ∧
        Slow.Gap vs (Voltages.applyP vs x.P)

/-- This more general statement starts from any positive weights. Its
    assertions about trajectories apply only to indices in the given list. -/
theorem from_weights (vs : List V) (es : List E) (src dst : E → V)
    (c : E → R) (A ell K : R) (ts : List T) (js : List J)
    (q : J → E → R) (base : E → R)
    (hK : 1 ≤ K) (nonempty : js ≠ [])
    (bp : ∀ e, 0 < base e) (bu : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (oracle : Oracle vs es src dst c A ell)
    (nd : ts.Nodup) (w : J → R) (pos : ∀ j, 0 < w j) :
    Slow.Found vs es src dst c A ∨
    ∃ (p : T → J → R) (lam load : T → E → R) (walk : T → Walk V E R),
      Weights.Trace js K (fun t => Pricing.score es q (fun e => Pricing.sketch (load t e))) p ts w ∧
      ∀ t, t ∈ ts →
        (∀ e, 2*lam t e = base e + total js (fun j => p t j * q j e)) ∧
        (∀ e, 0 ≤ load t e) ∧ (walk t).c = c ∧
        Valid vs es src dst ell (lam t) (load t) (walk t) ∧
        Slow.Gap vs (Voltages.applyP vs (walk t).P) := by
  induction ts generalizing w with
  | nil =>
    let zero : Walk V E R :=
      ⟨c, c, c, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0⟩
    exact Or.inr ⟨fun _ _ => 0, fun _ => base, fun _ => base, fun _ => zero,
      trivial, by intro t h; cases h⟩
  | cons a ts ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨p₀, lam₀, hnorm, formula, pl, ul⟩ := prices es js q base w nonempty pos bp bu qp qu
    rcases oracle lam₀ pl ul with found | ⟨x, l, hx, valid, nn, gap⟩
    · exact Or.inl found
    -- The tail is generated from the exact updated state of this round.
    rcases ih nd' _ (positive_update es q l K w hK pos qp) with found | ⟨p, lam, load, walk, tr, ok⟩
    · exact Or.inl found
    let p' := fun t => if t = a then p₀ else p t
    let lam' := fun t => if t = a then lam₀ else lam t
    let load' := fun t => if t = a then l else load t
    let walk' := fun t => if t = a then x else walk t
    have ne : ∀ t, t ∈ ts → t ≠ a := by
      intro t ht he
      subst t
      exact fresh ht
    refine Or.inr ⟨p', lam', load', walk', ?_, ?_⟩
    · rw [Weights.Trace]
      have hp : p' a = p₀ := ite_eq_left rfl
      have hl : load' a = l := ite_eq_left rfl
      rw [hp, hl]
      refine ⟨hnorm, trace_congr tr ?_ ?_⟩
      · intro t ht
        have e : load' t = load t := ite_eq_right (ne t ht)
        rw [e]
      · intro t ht
        exact (ite_eq_right (ne t ht)).symm
    · intro t ht
      rcases List.mem_cons.mp ht with h | mem
      · subst t
        simp only [lam', p', load', walk', ite_true]
        exact ⟨formula, nn, hx, valid, gap⟩
      · simp only [lam', p', load', walk', ite_eq_right (ne t mem)]
        exact ok t mem

/-- Either a sweep succeeds at this scale or an entire valid adaptive
    game exists, with the same exact loads used as sketch estimates. -/
theorem run (vs : List V) (es : List E) (src dst : E → V) (c : E → R)
    (A ell K : R) (L : R → R) (ts : List T) (js : List J)
    (q : J → E → R) (base : E → R)
    (hK : 1 ≤ K) (nd : ts.Nodup) (allT : ∀ t, t ∈ ts)
    (nonempty : js ≠ []) (allJ : ∀ j, j ∈ js)
    (rounds : 0 < total ts (fun _ => (1:R)))
    (enough : K*K * L (total js (fun _ => (1:R))) ≤ total ts (fun _ => (1:R)))
    (bp : ∀ e, 0 < base e) (bu : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (oracle : Oracle vs es src dst c A ell) :
    Slow.Found vs es src dst c A ∨
    ∃ (p : T → J → R) (lam load : T → E → R) (walk : T → Walk V E R),
      Game.Run ts es js K L q p base lam load load ∧
      (∀ t, (walk t).c = c) ∧
      (∀ t, Valid vs es src dst ell (lam t) (load t) (walk t)) ∧
      (∀ t, Slow.Gap vs (Voltages.applyP vs (walk t).P)) := by
  rcases from_weights vs es src dst c A ell K ts js q base hK nonempty bp bu qp qu
      oracle nd (fun _ => 1) (fun _ => OrderedRing.zero_lt_one) with found | ⟨p, lam, load, walk, tr, ok⟩
  · exact Or.inl found
  have h := fun t => ok t (allT t)
  have nn := fun t => (h t).2.1
  refine Or.inr ⟨p, lam, load, walk,
    ⟨rounds, enough, allT, allJ, nonempty, fun e => Preorder.le_of_lt (bp e), bu,
      fun t => (h t).1, nn, ?_, ?_, tr⟩,
    fun t => (h t).2.2.1, fun t => (h t).2.2.2.1, fun t => (h t).2.2.2.2⟩
  · intro t e
    have := nn t e
    grind
  · intro t e
    have := nn t e
    grind

variable [DecidableEq E]
  {vs : List V} {es : List E} {src dst : E → V}
  {A ell : R} {L : R → R} {I : Type}

/-- A single list of prices is independent of the target. The universal
    quantifier over targets is inside the fast branch, so they can be chosen
    after the last price update. The oracle input is discharged by
    UniformCut.oracle for connected graphs and positive capacities. -/
theorem fixed_scale (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (ts : List T) (js : List (E ⊕ I)) (test : I → Cut V R)
    (K H : R) (c base : E → R) (hK : 1 ≤ K)
    (nd : ts.Nodup) (allT : ∀ t, t ∈ ts) (nonempty : js ≠ []) (allJ : ∀ j, j ∈ js)
    (rounds : 0 < total ts (fun _ => (1:R)))
    (enough : K*K * L (total js (fun _ => (1:R))) ≤ total ts (fun _ => (1:R)))
    (bp : ∀ e, 0 < base e) (bu : total es base = 1) (pos : ∀ e, 0 ≤ c e)
    (si : ∀ i, Current.Normal es c src dst (test i))
    (large : ∀ i, total (test i).side (fun _ => (1:R)) ≤ Current.capacity es c src dst (test i) ∨
      total vs (fun _ => (1:R)) - total (test i).side (fun _ => (1:R)) ≤ Current.capacity es c src dst (test i))
    (oracle : Oracle vs es src dst c A ell) :
    Slow.Found vs es src dst c A ∨
      ∀ (target : Cut V R) (phi b : R), 0 ≤ phi →
      Current.Normal es c src dst target → Covers vs target test K →
      0 < b → b ≤ total target.side (fun _ => (1:R)) →
      b ≤ total vs (fun _ => (1:R)) - total target.side (fun _ => (1:R)) →
      H * Current.capacity es c src dst target = 2 * A * phi * b →
      H ≤ 8528 * A * phi := by
  let share := Current.shares c src dst
  let q := Game.tests test share
  have law := fun i => Current.concrete_law es (test i) c src dst pos (si i)
  have qp : ∀ j e, 0 ≤ q j e := by
    intro j e
    cases j with
    | inl a => simp only [q, Game.tests]; split <;> grind
    | inr i => exact (law i).nonneg e
  have qu : ∀ j, total es (q j) = 1 := by
    intro j
    cases j with
    | inl a =>
      have h := Game.point es (fun _ => (1:R)) a g.ndE
      simpa only [q, Game.tests, Semiring.mul_one, ite_eq_left (g.allE a)] using h
    | inr i => exact (law i).unit
  rcases run vs es src dst c A ell K L ts js q base hK nd allT nonempty allJ
      rounds enough bp bu qp qu oracle with found | ⟨p, lam, load, walk, game, same, legal, gaps⟩
  · exact Or.inl found
  · right
    intro target phi b hphi st cover bpos side other rel
    apply approximation g par ts js target test K H phi b c base lam load load p walk
      hK hphi pos st si cover game legal _ gaps large bpos side other rel
    intro t e
    rw [same t]
    exact le_refl _

end UniformCut.Adaptive
