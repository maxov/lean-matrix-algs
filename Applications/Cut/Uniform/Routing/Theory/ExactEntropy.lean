/-
  Exact finite Pinsker and priced-load constants.

  The proof is elementary. We first sharpen the logarithm bound by
  iterated square roots. Midpoint subdivision then sharpens the tangent
  inequality for x log x. Both steps use only dyadic growth in the field.
-/
import Applications.Cut.Uniform.Network.Theory.Energy

namespace UniformCut.ExactEntropy
open Std Lean.Grind CutCertificate CutEntropy Energy

variable {R V J E : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- Equivalent to the Archimedean property for ordered fields. -/
def Dyadic (R : Type) [Field R] [LE R] : Prop :=
  ∀ x y : R, (∀ m : Nat, (2:R)^m * x ≤ y) → x ≤ 0

/-- The usual Archimedean axiom is enough, since m ≤ 2^m. -/
theorem dyadic_of_archimedean
    (arch : ∀ z : R, ∃ m : Nat, z < @Nat.cast R Semiring.natCast m) : Dyadic R := by
  intro x y bound
  by_cases h : x ≤ 0
  · exact h
  have hx : 0 < x := by grind
  have hpow (m : Nat) : 1 + @Nat.cast R Semiring.natCast m ≤ (2:R)^m := by
    induction m with
    | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; grind
    | succ m ih =>
      rw [Semiring.natCast_succ, Semiring.pow_succ]
      have nn : 0 ≤ @Nat.cast R Semiring.natCast m := by
        clear ih
        induction m with
        | zero => rw [Semiring.natCast_zero]; exact le_refl _
        | succ m ih => rw [Semiring.natCast_succ]; grind
      have step : ∀ a b : R, 1+a ≤ b → 0 ≤ a → 1+(a+1) ≤ b*2 := by
        intro a b u v
        grind
      exact step _ _ ih nn
  obtain ⟨m,hm⟩ := arch (y*x⁻¹)
  have stronger : ∀ a b c : R, a < b → 1+b ≤ c → a < c := by intros; grind
  have lt := stronger _ _ _ hm (hpow m)
  have bad := OrderedRing.mul_lt_mul_of_pos_right lt hx
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hx), Semiring.mul_one] at bad
  have absurd : ∀ a b : R, a < b → b ≤ a → False := by intros; grind
  exact False.elim (absurd _ _ bad (bound m))

variable {L : R → R}

private theorem pow_pos (m : Nat) : 0 < (2:R)^m := by
  induction m with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ m ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih (by grind)

private theorem roots_order (roots : HasRoots R) {x y : R} (hy : 0 < y) (hxy : y ≤ x) :
    ∃ a b : R, 0 < b ∧ b ≤ a ∧ a*a = x ∧ b*b = y := by
  obtain ⟨a,ha,ex⟩ := roots x (by grind)
  obtain ⟨b,hb,ey⟩ := roots y (by grind)
  have hb' : 0 < b := by
    by_cases h : b = 0 <;> grind
  refine ⟨a, b, hb', ?_, ex, ey⟩
  by_cases h : b ≤ a
  · exact h
  have h' : a < b := by grind
  have l := OrderedRing.mul_lt_mul_of_pos_right h' hb'
  have r := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt h') ha
  grind

/-- The error of the logarithmic mean estimate contracts under square roots. -/
private theorem root_step {a b t z : R} (hb : 0 < b) (h : b ≤ a) (ht : 0 < t)
    (prev : t * (b * (2*(a-b) - (a+b)*z)) ≤ (a-b)^2) :
    (t*2) * (b*b * (2*(a*a-b*b) - (a*a+b*b)*(2*z))) ≤ (a*a-b*b)^2 := by
  have d0 : 0 ≤ a-b := by grind
  have aa := OrderedRing.sq_nonneg (a := a)
  have bb := OrderedRing.sq_nonneg (a := b)
  have dd := OrderedRing.sq_nonneg (a := a-b)
  have c : 0 ≤ 4*b*(a*a+b*b) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left prev c
  have h₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind : 0 ≤ 4*t) bb)
      (OrderedRing.mul_nonneg d0 dd)
  have h₃ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg d0 dd)
      (by grind : 0 ≤ a*a + 3*b*b)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < a+b by grind)).mp
  grind

private theorem log_dyadic (laws : Weights.LogLaws L) (roots : HasRoots R)
    (m : Nat) {x y : R} (hy : 0 < y) (hxy : y ≤ x) :
    (2:R)^m * (y * (2*(x-y) - (x+y)*(L x - L y))) ≤ (x-y)^2 := by
  induction m generalizing x y with
  | zero =>
    rw [Semiring.pow_zero, Semiring.one_mul]
    have hx : 0 < x := by grind
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (support laws (Preorder.le_of_lt hx) hy)
      (OrderedRing.mul_nonneg (Preorder.le_of_lt hy) (show 0 ≤ x+y by grind))
    have h₂ := OrderedRing.mul_nonneg (by grind : 0 ≤ x-y) (OrderedRing.sq_nonneg (a := x-y))
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hx).mp
    grind
  | succ m ih =>
    obtain ⟨a,b,hb,hab,ha2,hb2⟩ := roots_order roots hy hxy
    have ha : 0 < a := by grind
    subst x y
    rw [Semiring.pow_succ, laws.mul ha ha, laws.mul hb hb,
      show L a + L a - (L b + L b) = 2 * (L a - L b) by grind]
    exact root_step hb hab (pow_pos m) (ih hb hab)

theorem log_mean (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    {x y : R} (hy : 0 < y) (hxy : y ≤ x) :
    2*(x-y) ≤ (x+y)*(L x - L y) := by
  have h := arch _ _ (fun m => log_dyadic laws roots m hy hxy)
  rw [← OrderedAdd.sub_nonneg_iff]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hy).mp
  grind

theorem symmetric (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    {x y : R} (hx : 0 < x) (hy : 0 < y) :
    2*(x-y)^2 ≤ (x+y)*((x-y)*(L x - L y)) := by
  by_cases h : y ≤ x
  · have r := OrderedRing.mul_le_mul_of_nonneg_left (log_mean laws roots arch hy h)
      (by grind : 0 ≤ x-y)
    grind
  · have r := OrderedRing.mul_le_mul_of_nonneg_left (log_mean laws roots arch hx (by grind : x ≤ y))
      (by grind : 0 ≤ y-x)
    grind

variable [DecidableLE R]

theorem symmetric_linear (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    {x y : R} (hx : 0 < x) (hy : 0 < y) (d : R) :
    4*d*mag (x-y) - d*d*(x+y) ≤ 2*((x-y)*(L x - L y)) := by
  have sym := symmetric laws roots arch hx hy
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < x+y by grind)).mp
  unfold mag
  split
  · have q := OrderedRing.sq_nonneg (a := 2*(x-y)+d*(x+y))
    grind
  · have q := OrderedRing.sq_nonneg (a := 2*(x-y)-d*(x+y))
    grind

/-- Three times the error of a proposed lower tangent to the KL summand. -/
def err (L : R → R) (x y d : R) : R :=
  6*d*mag (x-y) - (2*d*d)*(x+2*y) - 3 * (x*(L x - L y) - x + y)

private theorem mid_mag {x m y : R} (hm : 2*m = x+y) :
    mag (x-m) = mag (m-y) ∧ mag (x-y) = 2 * mag (m-y) := by
  unfold mag
  split <;> split <;> split <;> grind

/-- Write D(x,y) = x (log x − log y) − x + y. At m = (x+y)/2 we have
    D(x,y) = D(x,m) + D(m,y) + (m-y)(log m − log y).
    The last term is controlled by symmetric_linear. Halving d at each
    step makes the quadratic parts of the desired bound agree exactly. -/
private theorem bisect (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    {x m y d u : R} (hx : 0 ≤ x) (hy : 0 < y) (hm : 2*m = x+y) (hu : 2*u = d) :
    err L x y d ≤ err L x m u + err L m y u := by
  have h := symmetric_linear laws roots arch (show 0 < m by grind) hy d
  have hmag := mid_mag hm
  unfold err
  rw [hmag.1, hmag.2]
  rw [← hu] at h ⊢
  have hx' : x = 2*m-y := by grind
  rw [hx']
  grind

omit [DecidableLE R] in
private theorem half (x : R) : ∃ m : R, 2*m = x := by
  refine ⟨(2:R)⁻¹*x, ?_⟩
  rw [← Semiring.mul_assoc, Field.mul_inv_cancel (by grind : (2:R) ≠ 0), Semiring.one_mul]

/-- On each of the 2ⁿ subintervals the linear error term has both d
    and the interval length reduced by 2ⁿ. Summing saves a factor 2ⁿ. -/
private theorem err_dyadic (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    (n : Nat) {x y : R} (hx : 0 ≤ x) (hy : 0 < y) (d : R) :
    (2:R)^n * err L x y d ≤ 6*d*mag (x-y) := by
  induction n generalizing x y d with
  | zero =>
    have h := support laws hx hy
    have c := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := d)) (show 0 ≤ x+2*y by grind)
    rw [Semiring.pow_zero, Semiring.one_mul]
    unfold err
    grind
  | succ n ih =>
    obtain ⟨m,hm⟩ := half (x+y)
    obtain ⟨u,hu⟩ := half d
    have mp : 0 < m := by grind
    have a := ih hx mp u
    have b := ih (Preorder.le_of_lt mp) hy u
    have h := OrderedRing.mul_le_mul_of_nonneg_left (bisect laws roots arch hx hy hm hu)
      (Preorder.le_of_lt (pow_pos (R := R) n))
    have hmag := mid_mag hm
    rw [hmag.1] at a
    rw [Semiring.pow_succ, hmag.2]
    have eq : 6*d*(2*mag (m-y)) = 24*u*mag (m-y) := by rw [← hu]; grind
    rw [eq]
    grind

/-- The scalar form of Pinsker, including a zero first coordinate. -/
theorem scalar (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    {x y : R} (hx : 0 ≤ x) (hy : 0 < y) (d : R) :
    6*d*mag (x-y) - (2*d*d)*(x+2*y) ≤ 3 * (x*(L x - L y) - x + y) := by
  have h := arch _ _ (fun n => err_dyadic laws roots arch n hx hy d)
  unfold err at h
  grind

/-- Pinsker with natural logarithms, in finite sums. -/
theorem pinsker (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R) (vs : List V)
    (p q : V → R) (d : R) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 ≤ q v)
    (sp : total vs p = 1) (sq : total vs q = 1)
    (tv : 2*d = total vs (fun v => mag (q v - p v))) :
    2 * (d*d) ≤ total vs (fun v => q v * (L (q v) - L (p v))) := by
  have bound := total_mono vs (fun v => scalar laws roots arch (hq v) (hp v) d)
  rw [total_sub, total_scale, total_scale, total_add, total_scale, total_scale, total_add,
      total_sub, sp, sq, ← tv] at bound
  grind

/-- The first-event identity, with a nonnegative remainder for stopping.
    We do not need to assume the stop law is a point mass. -/
theorem row (vs : List V) (js : List J) (L : R → R) (w : J → R)
    (p stop : V → R) (q : J → V → R) (tv : J → R)
    (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    (allV : ∀ v, v ∈ vs) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ v, 0 < p v) (sp : total vs p = 1)
    (hstop : ∀ v, 0 ≤ stop v)
    (hq : ∀ j v, 0 ≤ q j v) (sq : ∀ j, total vs (q j) = 1)
    (htv : ∀ j, 2 * tv j = total vs (fun v => mag (q j v - p v)))
    (mix : ∀ v, (1 + total js w) * p v =
        stop v + total js (fun j => w j * q j v)) :
    2 * total js (fun j => w j * (tv j * tv j)) ≤
        (1 + total js w) * entropy vs L p - total js (fun j => w j * entropy vs L (q j)) := by
  have bound : ∀ j, 2 * (tv j * tv j) ≤ cross vs L p (q j) - entropy vs L (q j) := by
    intro j
    rw [← cross_gap]
    exact pinsker laws roots arch vs p (q j) (tv j) hp (hq j) sp (sq j) (htv j)
  have local_le : ∀ j, 2 * (w j * (tv j * tv j)) ≤
      w j * cross vs L p (q j) - w j * entropy vs L (q j) := by
    intro j
    have := OrderedRing.mul_le_mul_of_nonneg_left (bound j) (hw j)
    grind
  have b := total_mono js local_le
  rw [total_scale, total_sub, cross_mixture] at b
  have coef : ∀ v, (- L (p v)) * total js (fun j => w j * q j v) ≤
      (1 + total js w) * (-(p v * L (p v))) := by
    intro v
    have pn := term_le_total vs p (fun z => Preorder.le_of_lt (hp z)) v (allV v)
    rw [sp] at pn
    have m : total js (fun j => w j * q j v) ≤ (1 + total js w) * p v := by
      rw [mix v]
      have := hstop v
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left m (neg_log_nonneg laws (hp v) pn)
    grind
  have upper := total_mono vs coef
  rw [total_scale vs (1 + total js w)] at upper
  unfold entropy
  unfold entropy at b
  grind

omit [DecidableLE R] in
private theorem rescale (es : List E) (w z : E → R) (B y : R) {a : R} (ha : 2*a = 1)
    (h : 2*B ≤ (1 + total es w) * y - total es (fun e => w e * z e)) :
    B ≤ (1 + total es w) * (a*y) - total es (fun e => w e * (a * z e)) := by
  have eq : (fun e => w e * (a * z e)) = (fun e => a * (w e * z e)) := by
    funext e
    grind
  rw [eq, total_scale]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (show 0 < (2:R) by grind)).mp
  have fac : ∀ x : R, 2 * (a*x) = x := by
    intro x
    rw [← Semiring.mul_assoc, ha, Semiring.one_mul]
  have scale : 2 * ((1 + total es w) * (a*y) - a * total es (fun e => w e * z e)) =
      (1 + total es w) * y - total es (fun e => w e * z e) := by
    calc
      _ = 2 * (a*((1 + total es w) * y - total es (fun e => w e * z e))) := by grind
      _ = _ := fac _
  rw [scale]
  exact h

variable [DecidableEq V]

/-- Final per-response price bound. The assumptions include the first-event
    identity for P, defined over all incident edges. In the intended walk,
    stop i v is 1 when i = v and zero elsewhere. -/
theorem price (vs : List V) (es : List E) (src dst : E → V)
    (c w lam load tv : E → R) (h alpha beta : V → R) (ell n : R)
    (L : R → R) (P stop : V → V → R)
    (laws : Weights.LogLaws L) (roots : HasRoots R) (arch : Dyadic R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (distinct : ∀ e, src e ≠ dst e)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hc : ∀ e, 0 < c e) (hw : ∀ e, 0 < w e)
    (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 ≤ beta i) (mass : total vs h ≤ 2)
    (hell : 0 < ell) (hcost : L n ≤ ell)
    (count : total vs (fun _ => (1:R)) = n) (hn : 0 < n)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hload : ∀ e, c e * load e = w e * tv e)
    (htv : ∀ e, 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v)))
    (hP : ∀ i v, 0 < P i v) (sp : ∀ i, total vs (P i) = 1)
    (hstop : ∀ i v, 0 ≤ stop i v)
    (mix : ∀ i v, (1 + total es (rowWeight src dst w i)) * P i v = stop i v +
      total es (fun e => rowWeight src dst w i e * P (other src dst i e) v)) :
    total es (fun e => lam e * (load e * load e)) ≤ 1 := by
  obtain ⟨a,ha⟩ := half (1:R)
  have a0 : 0 ≤ a := by grind
  let η := fun i => a * entropy vs L (P i)
  have nonneg (i v : V) : 0 ≤ P i v := Preorder.le_of_lt (hP i v)
  have wt (i : V) (e : E) : 0 ≤ rowWeight src dst w i e := by
    unfold rowWeight
    split
    · exact Preorder.le_of_lt (hw e)
    · split
      · exact Preorder.le_of_lt (hw e)
      · exact le_refl _
  have local_bound (i : V) :=
    ExactEntropy.row vs es L (rowWeight src dst w i) (P i) (stop i) (fun e => P (other src dst i e))
      (radius src dst tv i) laws roots arch allV (wt i) (hP i) (sp i) (hstop i)
      (fun e => nonneg (other src dst i e)) (fun e => sp (other src dst i e))
      (radius_is_tv vs src dst tv P htv i) (mix i)
  have g := gather vs es src dst w lam tv h alpha beta η nd allV distinct inc hh
    (fun i => rescale es (rowWeight src dst w i)
      (fun e => entropy vs L (P (other src dst i e))) _ _ ha (local_bound i))
  have mb := beta_mass vs es src dst w lam h alpha beta inc
  have scale : 2 * (a * L n) ≤ ell := by
    rw [← Semiring.mul_assoc, ha, Semiring.one_mul]
    exact hcost
  have cap := entropy_cap vs beta η ell (a * L n) hb (by rw [mb]; exact mass)
    (fun i => OrderedRing.mul_le_mul_of_nonneg_left
      (entropy_le laws vs (P i) (nonneg i) (sp i) n hn count) a0) scale hell
  have id := funext (fun e => load_identity (hc e) (hrate e) (hload e))
  rw [← id, total_scale] at g
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hell).mp
  rw [Semiring.mul_one]
  exact le_trans g cap

end UniformCut.ExactEntropy
