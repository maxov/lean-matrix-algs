/-
  Deterministic correctness of the noisy power test (lecture pp. 14, 23).

  Use a certified residual bound τ on the recentered iterates. Testing the
  residual against the slow eigenvector gives a geometric error bound 3τ
  for the surviving projection. Thus the sufficient separation condition is

       3^J |⟨v,g₀⟩| > 2^J ‖g₀‖ + 4^J (4τ).

  No probability laws are postulated. The starting vector may be arbitrary
  subject to this explicit lower bound on its projection.
-/
import Applications.Cut.Uniform.Network.Theory.Ground
import Applications.Cut.Uniform.Routing.Theory.Slow

namespace UniformCut.Spectral
open Std Lean.Grind CutCertificate

variable {R V E : Type} [Field R]

def dot (vs : List V) (x y : V → R) := total vs (fun i => x i * y i)

def form (es : List E) (src dst : E → V) (w : E → R) (x y : V → R) :=
  total es (fun e => w e * ((x (src e) - x (dst e)) * (y (src e) - y (dst e))))

def system [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (x : V → R) : V → R :=
  fun i => x i + total vs (fun j => Ground.adj es src dst w i j * (x i - x j))

/-- Finite summation by parts for D = I + L. -/
theorem weak [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (x y : V → R) :
    dot vs (system vs es src dst w x) y = dot vs x y + form es src dst w x y := by
  unfold dot form system
  simp only [Semiring.right_distrib, total_add, Ground.green vs es src dst w x y nd allV,
    Semiring.mul_assoc]

theorem commute (vs : List V) (x y : V → R) : dot vs x y = dot vs y x := by
  unfold dot
  apply congrArg (total vs)
  funext i
  grind

theorem self_adjoint [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (x y : V → R) :
    dot vs (system vs es src dst w x) y = dot vs x (system vs es src dst w y) := by
  rw [commute vs x (system _ _ _ _ _ _), weak vs es src dst w nd allV x y,
    weak vs es src dst w nd allV y x, commute vs x y]
  unfold form
  congr 1
  apply congrArg (total es)
  funext e
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem square_nonneg (vs : List V) (x : V → R) : 0 ≤ dot vs x x := by
  have h := total_mono vs (fun i => show 0 ≤ x i * x i by
    have := OrderedRing.sq_nonneg (a := x i)
    grind)
  rw [total_zero vs _ (fun _ => rfl)] at h
  exact h

theorem complete_square (vs : List V) (x y : V → R) (a b : R) :
    2*a*b*dot vs x y ≤ a*a*dot vs x x + b*b*dot vs y y := by
  unfold dot
  rw [←total_scale, ←total_scale, ←total_scale, ←total_add]
  apply total_mono
  intro i
  have h := OrderedRing.sq_nonneg (a := a*x i-b*y i)
  grind

/-- A version of Cauchy–Schwarz which also works with norm upper bounds. -/
theorem cauchy (vs : List V) (x y : V → R) (a b : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : dot vs x x ≤ a*a) (hy : dot vs y y ≤ b*b) :
    dot vs x y ≤ a*b := by
  have lower := square_nonneg vs x
  have lower' := square_nonneg vs y
  have prod := OrderedRing.mul_nonneg ha hb
  have aux : dot vs x y * dot vs x y ≤ dot vs x x * dot vs y y ∨ dot vs x y ≤ 0 := by
    by_cases h : 0 < dot vs x x
    · left
      have p := complete_square vs x y (dot vs x y) (dot vs x x)
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h).mp
      grind
    · by_cases k : 0 < dot vs y y
      · left
        have p := complete_square vs x y (dot vs y y) (dot vs x y)
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left k).mp
        grind
      · right
        have p := complete_square vs x y 1 1
        grind
  have step₁ := OrderedRing.mul_le_mul_of_nonneg_right hx lower'
  have step₂ := OrderedRing.mul_le_mul_of_nonneg_left hy (OrderedRing.mul_nonneg ha ha)
  by_cases h : a*b < dot vs x y
  · have p := OrderedRing.mul_lt_mul_of_pos_right h (show 0 < dot vs x y by grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt h) prod
    grind
  · grind

private theorem power_nonneg (a : R) (h : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem four (n : Nat) : (4:R)^n = (2:R)^n * (2:R)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ n ih => simp only [Semiring.pow_succ, ih]; grind

/-- Iterate both scalar inequalities without division. -/
theorem recurrences (n z : Nat → R) (τ : R) (J : Nat) (tol : 0 ≤ τ)
    (shrink : ∀ i, i < J → 2 * n (i+1) ≤ n i + τ)
    (survive : ∀ i, i < J → 3 * z i ≤ 4 * z (i+1) + 3 * τ) :
    2^J * n J ≤ n 0 + 2^J * τ ∧ 3^J * z 0 ≤ 4^J * (z J + 3 * τ) := by
  induction J with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ j ih =>
    have prev := ih (fun i h => shrink i (by omega)) (fun i h => survive i (by omega))
    have p := OrderedRing.mul_le_mul_of_nonneg_left (shrink j (by omega))
      (power_nonneg (2:R) (by grind) j)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (survive j (by omega))
      (power_nonneg (4:R) (by grind) j)
    simp only [Semiring.pow_succ]
    constructor <;> grind

theorem incompatible (n z : Nat → R) (τ : R) (J : Nat) (tol : 0 ≤ τ)
    (shrink : ∀ i, i < J → 2 * n (i+1) ≤ n i + τ)
    (survive : ∀ i, i < J → 3 * z i ≤ 4 * z (i+1) + 3 * τ)
    (projection : z J ≤ n J)
    (separation : 2^J * n 0 + 4^J * (4*τ) < 3^J * z 0) : False := by
  obtain ⟨h,k⟩ := recurrences n z τ J tol shrink survive
  have p := OrderedRing.mul_le_mul_of_nonneg_left h (power_nonneg (2:R) (by grind) J)
  have q := OrderedRing.mul_le_mul_of_nonneg_left projection (power_nonneg (4:R) (by grind) J)
  rw [four] at q k separation
  grind

/-- A high-energy iterate loses at least half the previous norm, up to the
    residual tolerance. Zero iterates are explicitly allowed here. -/
theorem contraction [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (g f r : V → R) (a b τ : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (tol : 0 ≤ τ)
    (hg : dot vs g g ≤ a*a) (hf : dot vs f f = b*b)
    (solve : ∀ i, system vs es src dst w f i = g i + r i)
    (hr : dot vs r r ≤ τ*τ)
    (fail : ¬(0 < dot vs f f ∧ form es src dst w f f ≤ dot vs f f)) :
    2*b ≤ a + τ := by
  by_cases z : 0 < b
  · have e := cauchy vs g f a b ha hb hg (by grind)
    have e' := cauchy vs r f τ b tol hb hr (by grind)
    have h := weak vs es src dst w nd allV f f
    have lhs : dot vs (system vs es src dst w f) f = dot vs g f + dot vs r f := by
      unfold dot
      simp only [solve, Semiring.right_distrib, total_add]
    rw [lhs] at h
    have p := OrderedRing.mul_pos z z
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left z).mp
    grind
  · grind

variable [DecidableLE R]

theorem projection_le (vs : List V) (x y : V → R) (a : R)
    (ha : 0 ≤ a) (hx : dot vs x x ≤ a*a) (unit : dot vs y y = 1) :
    mag (dot vs x y) ≤ a := by
  have p := cauchy vs x y a 1 ha (by grind) hx (by grind)
  let z := fun i => (-1:R)*x i
  have eq₁ : dot vs z z = dot vs x x := by
    unfold dot z
    apply congrArg (total vs)
    funext i
    grind
  have eq₂ : dot vs z y = (-1:R) * dot vs x y := by
    unfold dot z
    simp only [Semiring.mul_assoc, total_scale]
  have q := cauchy vs z y a 1 ha (by grind) (eq₁ ▸ hx) (by grind)
  rw [eq₂] at q
  unfold mag
  split <;> grind

private theorem survive_scalar (x y r d τ : R) (eig₁ : 0 ≤ d) (eig₂ : 3*d ≤ 4)
    (noise : mag r ≤ τ) (rel : x + r = d * y) :
    3 * mag x ≤ 4 * mag y + 3 * τ := by
  have a : -τ ≤ r ∧ r ≤ τ := by unfold mag at noise; split at noise <;> grind
  have b : 0 ≤ mag y := by unfold mag; split <;> grind
  have c : -mag y ≤ y ∧ y ≤ mag y := by unfold mag; split <;> grind
  have l := OrderedRing.mul_le_mul_of_nonneg_left c.1 eig₁
  have u := OrderedRing.mul_le_mul_of_nonneg_left c.2 eig₁
  have k := OrderedRing.mul_le_mul_of_nonneg_right eig₂ b
  unfold mag at *
  split <;> grind

/-- The scalar component along an eigenvector of D with eigenvalue at most
    4/3 (equivalently a direction of P with eigenvalue at least 3/4). -/
theorem survival [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (g f r v : V → R) (d τ : R)
    (unit : dot vs v v = 1) (eig₁ : 0 ≤ d) (eig₂ : 3*d ≤ 4)
    (eig : ∀ i, system vs es src dst w v i = d * v i)
    (tol : 0 ≤ τ) (solve : ∀ i, system vs es src dst w f i = g i + r i)
    (hr : dot vs r r ≤ τ*τ) :
    3 * mag (dot vs g v) ≤ 4 * mag (dot vs f v) + 3 * τ := by
  have h := self_adjoint vs es src dst w nd allV f v
  have lhs : dot vs (system vs es src dst w f) v = dot vs g v + dot vs r v := by
    unfold dot
    simp only [solve, Semiring.right_distrib, total_add]
  have rhs : dot vs f (system vs es src dst w v) = d * dot vs f v := by
    unfold dot
    rw [← total_scale]
    apply congrArg (total vs)
    funext i
    rw [eig]
    grind
  rw [lhs, rhs] at h
  exact survive_scalar _ _ _ _ _ eig₁ eig₂ (projection_le vs r v τ tol hr unit) h

/-- Any sufficiently visible slow direction forces a successful sweep.
    The residual and starting projection bounds are input conditions.
    No randomness or independence assumption occurs in this implication. -/
theorem detectable [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (g r : Nat → V → R) (n : Nat → R) (v : V → R) (d τ : R) (J : Nat)
    (unit : dot vs v v = 1) (eig₁ : 0 ≤ d) (eig₂ : 3*d ≤ 4)
    (eig : ∀ i, system vs es src dst w v i = d * v i)
    (tol : 0 ≤ τ)
    (norm : ∀ i, i ≤ J → 0 ≤ n i ∧ dot vs (g i) (g i) = n i * n i)
    (solve : ∀ i, i < J → ∀ u, system vs es src dst w (g (i+1)) u = g i u + r i u)
    (residual : ∀ i, i < J → dot vs (r i) (r i) ≤ τ*τ)
    (separation : 2^J * n 0 + 4^J * (4*τ) < 3^J * mag (dot vs (g 0) v)) :
    ∃ i, i < J ∧ 0 < dot vs (g (i+1)) (g (i+1)) ∧
      form es src dst w (g (i+1)) (g (i+1)) ≤ dot vs (g (i+1)) (g (i+1)) := by
  apply Classical.byContradiction
  intro fail
  apply incompatible n (fun i => mag (dot vs (g i) v)) τ J tol _ _ _ separation
  · intro i hi
    obtain ⟨ha,hg⟩ := norm i (by omega)
    obtain ⟨hb,hf⟩ := norm (i+1) (by omega)
    exact contraction vs es src dst w nd allV _ _ _ _ _ τ ha hb tol (by rw [hg]; grind)
      hf (solve i hi) (residual i hi) (fun h => fail ⟨i,hi,h⟩)
  · intro i hi
    exact survival vs es src dst w nd allV _ _ _ v d τ unit eig₁ eig₂ eig tol (solve i hi)
      (residual i hi)
  · obtain ⟨ha,hg⟩ := norm J (by omega)
    exact projection_le vs _ _ _ ha (by rw [hg]; grind) unit

section Centering

omit [DecidableLE R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem projection_shift (vs : List V) (x v : V → R) (m : R) (cv : total vs v = 0) :
    dot vs (fun i => x i - m) v = dot vs x v := by
  have p (i : V) : (x i - m) * v i = x i * v i + (-m) * v i := by grind
  unfold dot
  simp only [p, total_add, total_scale, cv]
  grind

omit [DecidableLE R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (x : V → R) :
    total vs (system vs es src dst w x) = total vs x := by
  have h := weak vs es src dst w nd allV x (fun _ => 1)
  unfold dot form at h
  rw [total_zero es _ (by intro; grind)] at h
  simpa only [Semiring.mul_one, Semiring.add_zero] using h

omit [DecidableLE R] in
/-- Centering a raw approximate solution preserves the residual guarantee.
    Here f is the centered solution and f + m is the raw one. -/
theorem recenter [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (g f r : V → R) (m τ : R)
    (cg : total vs g = 0) (cf : total vs f = 0)
    (raw : ∀ i, system vs es src dst w (fun j => f j + m) i = g i + r i)
    (tol : dot vs r r ≤ τ*τ) :
    let r' := fun i => r i - m
    (∀ i, system vs es src dst w f i = g i + r' i) ∧ dot vs r' r' ≤ τ*τ := by
  let rr := fun i => r i - m
  have eq (i : V) : system vs es src dst w f i = g i + rr i := by
    have h := raw i
    have shift (j : V) : f i + m - (f j + m) = f i - f j := by grind
    unfold system at h ⊢
    simp only [shift] at h
    unfold rr
    grind
  have c := mass vs es src dst w nd allV f
  have heq : system vs es src dst w f = (fun i => g i + rr i) := funext eq
  rw [heq, total_add, cg, cf] at c
  have c' : total vs rr = 0 := by grind
  have bound := Ground.centered_norm vs rr (-m) c'
  have clearM (i : V) : rr i - -m = r i := by unfold rr; grind
  simp only [clearM] at bound
  exact ⟨eq, IsPreorder.le_trans _ _ _ bound tol⟩

/-- Full finite-vector test with residuals measured before recentering.
    Either the sweep test succeeds or no slow direction was visible at the
    prescribed threshold. In the latter case the independent start and
    finite-dimensional spectral theorem are separate proof obligations. -/
theorem test [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (g r : Nat → V → R) (m n : Nat → R) (τ : R) (J : Nat)
    (tol : 0 ≤ τ)
    (norm : ∀ i, i ≤ J → 0 ≤ n i ∧ dot vs (g i) (g i) = n i * n i)
    (center : ∀ i, i ≤ J → total vs (g i) = 0)
    (raw : ∀ i, i < J → ∀ u, system vs es src dst w (fun j => g (i+1) j + m i) u =
      g i u + r i u)
    (residual : ∀ i, i < J → dot vs (r i) (r i) ≤ τ*τ) :
    (∃ i, i < J ∧ total vs (g (i+1)) = 0 ∧ 0 < dot vs (g (i+1)) (g (i+1)) ∧
      form es src dst w (g (i+1)) (g (i+1)) ≤ dot vs (g (i+1)) (g (i+1))) ∨
    (∀ (v : V → R) (d : R), dot vs v v = 1 → 0 ≤ d → 3*d ≤ 4 →
      (∀ i, system vs es src dst w v i = d * v i) →
      3^J * mag (dot vs (g 0) v) ≤ 2^J * n 0 + 4^J * (4*τ)) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro failed v d unit eig₁ eig₂ eig
  have step (i : Nat) (hi : i < J) := recenter vs es src dst w nd allV (g i) (g (i+1))
    (r i) (m i) τ (center i (by omega)) (center (i+1) (by omega)) (raw i hi) (residual i hi)
  apply Classical.byContradiction
  intro h
  obtain ⟨i,hi,p⟩ := detectable vs es src dst w nd allV g (fun i j => r i j - m i) n
    v d τ J unit eig₁ eig₂ eig tol norm (fun i hi => (step i hi).1) (fun i hi => (step i hi).2)
    (by grind)
  exact failed ⟨i,hi,center _ (by omega),p⟩

end Centering

/-- The visibility condition holds when failure of a gap supplies one unit
    slow direction whose initial projection clears the deterministic threshold.
    Its probability is outside this theorem. The first alternative provides
    an actual tested iterate and a grid endpoint for the two-sided sweep. -/
theorem sweep_or_gap [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (c w lam : E → R) (h alpha beta : V → R) (A ell : R)
    (P : (V → R) → V → R) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (hc : ∀ e, 0 ≤ c e) (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hdom : ∀ i, alpha i ≤ 2 * beta i)
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (g r : Nat → V → R) (m n : Nat → R) (τ : R) (J : Nat)
    (tol : 0 ≤ τ)
    (norm : ∀ i, i ≤ J → 0 ≤ n i ∧ dot vs (g i) (g i) = n i * n i)
    (center : ∀ i, i ≤ J → total vs (g i) = 0)
    (raw : ∀ i, i < J → ∀ u, system vs es src dst w (fun j => g (i+1) j + m i) u =
      g i u + r i u)
    (residual : ∀ i, i < J → dot vs (r i) (r i) ≤ τ*τ)
    (visible : ¬ Slow.Gap vs P → ∃ (v : V → R) (d : R),
      dot vs v v = 1 ∧ 0 ≤ d ∧ 3*d ≤ 4 ∧
      (∀ i, system vs es src dst w v i = d * v i) ∧
      2^J * n 0 + 4^J * (4*τ) < 3^J * mag (dot vs (g 0) v)) :
    (∃ (i : Nat) (u : R) (b : Bool) (s : R),
      let t := fun j => g (i+1) j - u
      i < J ∧ Sweep.Median vs t ∧ 0 ≤ s ∧ s ∈ (0 :: vs.map (fun j => Sweep.part b (t j))) ∧
      Sweep.Good vs es src dst c A (Sweep.side b t s)) ∨ Slow.Gap vs P := by
  rcases test vs es src dst w nd allV g r m n τ J tol norm center raw residual with ok | lost
  · obtain ⟨i,hi,cg,pos,low⟩ := ok
    obtain ⟨u,med⟩ := Sweep.median vs (g (i+1))
    obtain ⟨b,s,hs,good⟩ := Slow.cheap_at vs es src dst c w lam h (g (i+1)) alpha beta
      A ell u allV hc inc hw hh hrate hdom hA hell hcost cg pos med low
    obtain ⟨s',mem,hs',eq⟩ := Sweep.finite_grid vs (fun j => g (i+1) j - u) allV b s hs
    rw [←eq] at good
    exact Or.inl ⟨i,u,b,s',hi,med,hs',mem,good⟩
  · right
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,d,unit,e₁,e₂,eig,sep⟩ := visible bad
    have := lost v d unit e₁ e₂ eig
    grind

end UniformCut.Spectral
