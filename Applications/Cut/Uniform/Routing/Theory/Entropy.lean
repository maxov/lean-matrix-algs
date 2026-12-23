/-
  Elementary finite entropy inequalities for the priced walk.

  We use natural logarithms only on positive arguments. Products at zero
  are handled by multiplication by zero. A finite Hellinger-distance proof
  gives KL ≥ TV², sufficient with ℓ = 2 log(2n).
-/
import Applications.Cut.Uniform.Weights.Theory.Basic

namespace UniformCut.CutEntropy
open Std Lean.Grind CutCertificate

variable {R V J : Type} [Field R]

def entropy (vs : List V) (L : R → R) (p : V → R) : R :=
  total vs (fun v => -(p v * L (p v)))

theorem total_sub (xs : List V) (f g : V → R) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_neg (xs : List V) (f : V → R) :
    total xs (fun i => - f i) = - total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def HasRoots (R : Type) [Field R] [LE R] : Prop :=
  ∀ x : R, 0 ≤ x → ∃ a : R, 0 ≤ a ∧ a*a = x

variable {L : R → R}

theorem support (laws : Weights.LogLaws L) {x y : R} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (L x - L y) ≥ x - y := by
  by_cases h : x = 0
  · subst x
    grind
  · have x0 : 0 < x := by grind
    have := laws.support hy x0
    grind

theorem hellinger (laws : Weights.LogLaws L) {x y : R}
    (hx : 0 ≤ x) (hy : 0 < y) :
    (x-y)^2 ≤ x*x * (L (x*x) - L (y*y)) - x*x + y*y := by
  by_cases ex : x = 0
  · subst x
    grind
  have xp : 0 < x := by grind
  rw [laws.mul xp xp, laws.mul hy hy]
  have le := OrderedRing.mul_le_mul_of_nonneg_left (support laws hx hy) hx
  grind

variable [DecidableLE R]

theorem scalar (laws : Weights.LogLaws L) (roots : HasRoots R) (a b t : R)
    (ha : 0 ≤ a) (hb : 0 < b) :
    2*t * mag (a-b) ≤
      2 * (a * (L a - L b) - a + b) + (t*t) * (a+b) := by
  obtain ⟨x,hx,ex⟩ := roots a ha
  obtain ⟨y,hy,ey⟩ := roots b (by grind)
  have yp : 0 < y := by
    by_cases z : y = 0
    · grind
    · grind
  subst a b
  have h := hellinger laws hx yp
  have s := OrderedRing.sq_nonneg (a := t*(x-y))
  unfold mag
  split
  · have s' := OrderedRing.sq_nonneg (a := 2*(x-y) + t*(x+y))
    grind
  · have s' := OrderedRing.sq_nonneg (a := 2*(x-y) - t*(x+y))
    grind

/-- A finite Pinsker substitute. d is the total variation distance.
    Applying the scalar inequality at t=d avoids any division by d. -/
theorem tv_sq (laws : Weights.LogLaws L) (roots : HasRoots R) (vs : List V)
    (p q : V → R) (d : R) (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 ≤ q v)
    (sp : total vs p = 1) (sq : total vs q = 1)
    (tv : 2*d = total vs (fun v => mag (q v - p v))) :
    d*d ≤ total vs (fun v => q v * (L (q v) - L (p v))) := by
  have bound := total_mono vs (fun v => scalar laws roots (q v) (p v) d (hq v) (hp v))
  rw [total_scale, total_add, total_scale, total_scale, total_add, total_sub,
      total_add, sp, sq, ← tv] at bound
  grind

omit [DecidableLE R] in
theorem entropy_le (laws : Weights.LogLaws L) (vs : List V)
    (p : V → R) (hp : ∀ v, 0 ≤ p v) (sp : total vs p = 1)
    (n : R) (hn : 0 < n) (count : total vs (fun _ => (1:R)) = n) :
    entropy vs L p ≤ L n := by
  have h₁ := laws.mul hn (Field.IsOrdered.inv_pos_iff.mpr hn)
  rw [Field.mul_inv_cancel (by grind : n ≠ 0)] at h₁
  have l1 := laws.mul (OrderedRing.zero_lt_one (R := R)) OrderedRing.zero_lt_one
  rw [Semiring.one_mul] at l1
  have l : L n⁻¹ = -L n := by grind
  have c : ∀ v, -(p v * L (p v)) ≤ n⁻¹ - p v + (L n) * p v := by
    intro v
    have h := support laws (hp v) (Field.IsOrdered.inv_pos_iff.mpr hn)
    rw [l] at h
    grind
  have b := total_mono vs c
  rw [total_add, total_sub, total_scale, total_const vs n⁻¹, count, sp,
      Field.inv_mul_cancel (by grind : n ≠ 0)] at b
  unfold entropy
  grind

omit [DecidableLE R] in
theorem neg_log_nonneg (laws : Weights.LogLaws L) {x : R} (h : 0 < x) (h' : x ≤ 1) :
    0 ≤ -L x := by
  have := laws.upper h
  grind

def cross (vs : List V) (L : R → R) (p q : V → R) : R :=
  total vs (fun v => (- L (p v)) * q v)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem cross_gap (vs : List V) (p q : V → R) (L : R → R) :
    total vs (fun v => q v * (L (q v) - L (p v))) =
      cross vs L p q - entropy vs L q := by
  unfold cross entropy
  rw [← total_sub]
  exact congrArg (total vs) (funext fun v => by grind)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem cross_mixture (vs : List V) (js : List J) (L : R → R)
    (p : V → R) (q : J → V → R) (w : J → R) :
    total js (fun j => w j * cross vs L p (q j)) =
      total vs (fun v => (- L (p v)) * total js (fun j => w j * q j v)) := by
  have pull : ∀ j, w j * cross vs L p (q j) =
      total vs (fun v => (- L (p v)) * (w j * q j v)) := by
    intro j
    unfold cross
    rw [← total_scale]
    exact congrArg (total vs) (funext fun v => by grind)
  simp only [pull]
  rw [total_swap js vs (fun j v => (-L (p v)) * (w j * q j v))]
  simp only [total_scale]

/-- The first-event identity, with a nonnegative remainder for stopping.
    We do not need to assume the stop law is a point mass. -/
theorem row (vs : List V) (js : List J) (L : R → R) (w : J → R)
    (p stop : V → R) (q : J → V → R) (tv : J → R)
    (laws : Weights.LogLaws L) (roots : HasRoots R)
    (allV : ∀ v, v ∈ vs) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ v, 0 < p v) (sp : total vs p = 1)
    (hstop : ∀ v, 0 ≤ stop v)
    (hq : ∀ j v, 0 ≤ q j v) (sq : ∀ j, total vs (q j) = 1)
    (htv : ∀ j, 2 * tv j = total vs (fun v => mag (q j v - p v)))
    (mix : ∀ v, (1 + total js w) * p v =
        stop v + total js (fun j => w j * q j v)) :
    total js (fun j => w j * (tv j * tv j)) ≤
        (1 + total js w) * entropy vs L p - total js (fun j => w j * entropy vs L (q j)) := by
  have bound : ∀ j, (tv j * tv j) ≤ cross vs L p (q j) - entropy vs L (q j) := by
    intro j
    rw [← cross_gap]
    exact tv_sq laws roots vs p (q j) (tv j) hp (hq j) sp (sq j) (htv j)
  have local_le : ∀ j, w j * (tv j * tv j) ≤
      w j * cross vs L p (q j) - w j * entropy vs L (q j) := by
    intro j
    have := OrderedRing.mul_le_mul_of_nonneg_left (bound j) (hw j)
    grind
  have b := total_mono js local_le
  rw [total_sub, cross_mixture] at b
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

end UniformCut.CutEntropy
