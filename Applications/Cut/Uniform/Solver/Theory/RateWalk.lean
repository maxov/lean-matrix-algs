/-
  Turn relative-energy accuracy for a sequence of solves into every
  numerical premise needed to certify a walk at clipped capacities.
-/
import Applications.Cut.Uniform.Solver.Theory.SDD
import Applications.Cut.Uniform.Rounding.Theory.Conditioning

noncomputable section
namespace UniformCut.SDD
open Spectral CutCertificate Ground Conditioning Sides RealCut

variable {V E J : Type} [DecidableEq V] {vs : List V} {es : List E}
  {src dst : E → V} {u lam load c w : E → ℝ} {α : V → ℝ} {t ε : ℝ} {F X : Side ℝ vs}
  {js : List J} {q : J → E → ℝ} {weights p : J → ℝ}

/-- A single rate precision depending only on n and m. -/
def rate_precision (vs : List V) (es : List E) : ℝ :=
  let lo := (8 * count ℝ es)⁻¹
  tolerance es 1 lo⁻¹ (aMax (count ℝ vs) (count ℝ es)) 1 (lo / (2*iters vs))

omit [DecidableEq V] in
theorem rate_precision_pos (np : 0 < count ℝ vs) (mp : 0 < count ℝ es) :
    0 < rate_precision vs es := by
  have hk : 0 < (iters vs : ℝ) := by
    exact_mod_cast (show 0 < iters vs by unfold iters; omega)
  unfold rate_precision tolerance upper aMax cMax spread
  positivity

private theorem nonnegative (x : Walk V E ℝ) (v : Valid vs es src dst (ell vs) lam load x)
    (e : E) : 0 ≤ load e := by
  have nn := CutCertificate.total_nonneg vs _ (fun j => Current.mag_nonneg (x.P (dst e) j - x.P (src e) j))
  rw [← v.variation] at nn
  apply le_of_mul_le_mul_left _ (v.capPos e)
  rw [mul_zero,v.loads]
  exact mul_nonneg (v.ratePos e).le (by linarith)

omit [DecidableEq V] in
private theorem iteration_budget (vs : List V) :
    total vs (fun _ => (1:ℝ)) ≤ (2:ℝ)^(2^iters vs:ℕ) := by
  rw [count_list]
  exact le_trans (Nat.find_spec (iter_exists vs)) (pow_le_pow_right₀ (by norm_num)
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _)))

/-- This call is certified directly from the price formula, clipped
    scaling and the solver's relative energy guarantees. In particular
    the positivity of the values under the square roots is a conclusion. -/
theorem rate_walk (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (ne : js ≠ []) (wp : ∀ j, 0 < weights j)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (norm : ∀ j, weights j = total js weights * p j)
    (price : ∀ e, 2 * lam e = uniform es e + total js (fun j => p j * q j e))
    (scale : ∀ e, value vs es (Clipping.clip vs es t u) src dst X * c e =
       2 * factor vs * Clipping.clip vs es t u e)
    (degree : ∀ i, total vs (adj es src dst lam i) = 2 * α i)
    (h y : ℕ → V → ℝ) (init : h 0 = fun _ => 1)
    (root : ∀ r, r < iters vs → ∀ i, h (r+1) i = Real.sqrt (y r i))
    (solver : ∀ r, r < iters vs → Approx vs es src dst (fun i => (h r i)⁻¹)
      (raw vs c lam) (target (iters vs) r α) (y r) ε)
    (lo : 0 ≤ ε) (hi : ε ≤ rate_precision vs es)
    (rateEq : ∀ e, w e = raw vs c lam e * (h (iters vs) (src e) + h (iters vs) (dst e))) :
    (∀ r, r < iters vs → ∀ i, 0 < y r i) ∧
    ∃ (β : V → ℝ) (tv load : E → ℝ) (P : V → V → ℝ),
      let z : Walk V E ℝ := ⟨c,w,tv,h (iters vs),α,β,P⟩
      Persistent.Call vs es src dst js q (Clipping.clip vs es t u) (uniform es)
        (factor vs) (ell vs) weights X p lam load z ∧ Box vs es z lam := by
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  obtain ⟨unit,prices⟩ := price_box G mp ne wp qp qu norm price
  let low := (8 * count ℝ es)⁻¹
  let W := aMax (count ℝ vs) (count ℝ es)
  let a := raw vs c lam
  let k := iters vs
  have lp : 0 < low := by unfold low; positivity
  have l1 : low ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Clipping.edges cert])
  have floor (i) : 2 * low ≤ α i := by
    have est := degree_floor G n conn mp (fun e => (prices e).1) degree i
    exact le_trans (by unfold low; apply le_of_eq; field_simp; ring) est
  have au := WalkChoice.alpha_unit vs es src dst lam α G.ndV G.allV unit degree
  have cp (e) : 0 < c e := lt_of_lt_of_le (by unfold cDen spread; positivity)
    (capacities G n conn cert X scale e).1
  have ap (e) : 0 < a e := lt_of_lt_of_le (by unfold aDen cDen spread; positivity)
    (raw_rates G n conn cert X scale prices e).1
  have aw (e) : 0 ≤ a e ∧ a e ≤ W :=
    ⟨(ap e).le,(raw_rates G n conn cert X scale prices e).2⟩
  have wn : 0 ≤ W := by unfold W aMax cMax spread; positivity
  obtain ⟨box,yp,tr⟩ := rate_trace G lp l1 floor au wn aw h y init root solver lo hi
  have ident (e) : c e * c e = ell vs * lam e * a e := by
    have lm : 0 < lam e := lt_of_lt_of_le (by positivity) (prices e).1
    have ep := (bounds vs n).1.ellpos
    unfold a raw
    rw [mul_div_cancel₀ _ (mul_pos ep lm).ne',sq]
  have eq (r) (hr : r < k) : Rates.sqv (h (r+1)) = y r := by
    funext i
    unfold Rates.sqv
    rw [root r hr i,Real.mul_self_sqrt ((yp r hr) i).le]
  let f := fun r i => (h r i)⁻¹ * y r i
  have err (r) (hr : r < k) (i) :
      -α i ≤ Rates.residual k r (α i) (Rates.effective vs (adj es src dst a) h f r i) ∧
      Rates.residual k r (α i) (Rates.effective vs (adj es src dst a) h f r i) ≤ α i := by
    unfold Rates.effective
    rw [eq r hr]
    exact (rate G hr lp floor au (box r hr.le) wn aw (solver r hr) lo hi).2 i
  have hp : ∀ i, 0 < α i := fun i => lt_of_lt_of_le (by positivity) (floor i)
  obtain ⟨β,tv,l,P,v⟩ := WalkChoice.valid vs es src dst c a w lam α (ell vs) k h f G conn
    cp ap unit degree hp ident init tr.root tr.diag err (iteration_budget vs) rateEq
  let z : Walk V E ℝ := ⟨c,w,tv,h k,α,β,P⟩
  have call : Persistent.Call vs es src dst js q (Clipping.clip vs es t u) (uniform es)
      (factor vs) (ell vs) weights X p lam l z := ⟨norm,price,scale,v,nonnegative z v⟩
  exact ⟨yp,β,tv,l,P,call,of_call G n conn cert ne wp qp qu call⟩

variable {x : Walk V E ℝ} {B τ : ℝ}

/-- The same upper bound works for every matrix I + L_w encountered
    on this graph. Only the right-side bound and requested residual vary. -/
def walk_precision (vs : List V) (es : List E) (B τ : ℝ) : ℝ :=
  tolerance es 1 1 (wMax (count ℝ vs) (count ℝ es)) B τ

private theorem box_solve (G : Graph vs es src dst) (np : 0 < count ℝ vs)
    (mp : 0 < count ℝ es) (box : Box vs es x lam) {g y : V → ℝ}
    (solver : Approx vs es src dst (fun _ => 1) x.w g y ε)
    (size : dot vs g g ≤ B^2) (nn : 0 ≤ B) (tol : 0 ≤ τ)
    (lo : 0 ≤ ε) (hi : ε ≤ walk_precision vs es B τ) :
    ∃ r : V → ℝ, (∀ i, system vs es src dst x.w y i = g i + r i) ∧
      dot vs r r ≤ τ*τ ∧ ∀ i, -τ ≤ r i ∧ r i ≤ τ := by
  refine resolvent G (by unfold wMax aMax cMax spread; positivity) ?_ solver size nn tol lo hi
  intro e
  exact ⟨le_trans (by unfold wDen aDen cDen spread; positivity) (box.walk e).1,(box.walk e).2⟩

/-- The bound on the first power right side suffices for all failed
    iterates. The contraction estimate is applied after recentering. -/
theorem power_miss_of_bounded (G : Graph vs es src dst) (np : 0 < count ℝ vs)
    (mp : 0 < count ℝ es) (box : Box vs es x lam)
    (g : ℕ → V → ℝ) (shift : ℕ → ℝ) (J : ℕ)
    (center : ∀ i, i ≤ J → total vs (g i) = 0)
    (size : dot vs (g 0) (g 0) ≤ B^2) (tol : 0 ≤ τ) (small : τ ≤ B)
    (lo : 0 ≤ ε) (hi : ε ≤ walk_precision vs es B τ)
    (solver : ∀ i, i < J → dot vs (g i) (g i) ≤ B^2 →
      Approx vs es src dst (fun _ => 1) x.w (g i)
      (fun j => g (i+1) j + shift i) ε)
    (failed : ∀ i, i < J → 0 < dot vs (g (i+1)) (g (i+1)) →
      ¬ form es src dst x.w (g (i+1)) (g (i+1)) ≤ dot vs (g (i+1)) (g (i+1))) :
    (∀ i, i ≤ J → dot vs (g i) (g i) ≤ B^2) ∧
    ∃ m : Observed.Miss vs es src dst x,
      m.g = g ∧ m.shift = shift ∧ m.steps = J ∧ m.τ = τ := by
  have nn := tol.trans small
  have size' (i : ℕ) (h : i ≤ J) : dot vs (g i) (g i) ≤ B^2 := by
    induction i with
    | zero => exact size
    | succ i ih =>
      have prev := ih (by omega)
      obtain ⟨r,raw,err,_⟩ := box_solve G np mp box (solver i h prev) prev nn tol lo hi
      obtain ⟨eq,bd⟩ := recenter vs es src dst x.w G.ndV G.allV (g i) (g (i+1)) r (shift i) τ
        (center i (by omega)) (center (i+1) h) raw err
      have norm := Real.mul_self_sqrt (square_nonneg vs (g (i+1)))
      have bound := contraction vs es src dst x.w G.ndV G.allV (g i) (g (i+1)) _
        B _ τ nn (Real.sqrt_nonneg _) tol (by rwa [←sq]) norm.symm eq bd
        (fun h' => failed i h h'.1 h'.2)
      exact (Real.sqrt_le_iff.mp (show Real.sqrt (dot vs (g (i+1)) (g (i+1))) ≤ B by
        linarith)).2
  have shot := fun i (h : i < J) =>
    box_solve G np mp box (solver i h (size' i h.le)) (size' i h.le) nn tol lo hi
  let r := fun i => if h : i < J then Classical.choose (shot i h) else fun _ => 0
  have raw (i) (h : i < J) : ∀ j,
      system vs es src dst x.w (fun v => g (i+1) v + shift i) j = g i j + r i j := by
    simp only [r,dite_eq_left h]
    exact (Classical.choose_spec (shot i h)).1
  have err (i) (h : i < J) : dot vs (r i) (r i) ≤ τ*τ := by
    simp only [r,dite_eq_left h]
    exact (Classical.choose_spec (shot i h)).2.1
  exact ⟨size',⟨g,r,shift,τ,J,tol,center,raw,err,failed⟩,rfl,rfl,rfl,rfl⟩

theorem power_miss (G : Graph vs es src dst) (np : 0 < count ℝ vs)
    (mp : 0 < count ℝ es) (box : Box vs es x lam)
    (g : ℕ → V → ℝ) (shift : ℕ → ℝ) (J : ℕ)
    (center : ∀ i, i ≤ J → total vs (g i) = 0)
    (size : dot vs (g 0) (g 0) ≤ B^2) (tol : 0 ≤ τ) (small : τ ≤ B)
    (lo : 0 ≤ ε) (hi : ε ≤ walk_precision vs es B τ)
    (solver : ∀ i, i < J → Approx vs es src dst (fun _ => 1) x.w (g i)
      (fun j => g (i+1) j + shift i) ε)
    (failed : ∀ i, i < J → 0 < dot vs (g (i+1)) (g (i+1)) →
      ¬ form es src dst x.w (g (i+1)) (g (i+1)) ≤ dot vs (g (i+1)) (g (i+1))) :
    (∀ i, i ≤ J → dot vs (g i) (g i) ≤ B^2) ∧
    ∃ m : Observed.Miss vs es src dst x,
      m.g = g ∧ m.shift = shift ∧ m.steps = J ∧ m.τ = τ := by
  exact power_miss_of_bounded G np mp box g shift J center size tol small lo hi
    (fun i h _ => solver i h) failed

/-- Probe input streams may be extended by zeros after the active list.
    The chosen medians satisfy the numerical batch interface. -/
theorem sketch_batch (G : Graph vs es src dst) (np : 0 < count ℝ vs)
    (mp : 0 < count ℝ es) (box : Box vs es x lam)
    (g y : ℕ → V → ℝ) (js : List ℕ) (shift : ℕ → ℝ) (estimate : E → ℝ)
    (size : ∀ j, dot vs (g j) (g j) ≤ B^2) (nn : 0 ≤ B) (tol : 0 ≤ τ)
    (small : τ ≤ (probeDen (count ℝ vs) (count ℝ es))⁻¹)
    (lo : 0 ≤ ε) (hi : ε ≤ walk_precision vs es B τ)
    (solver : ∀ j, Approx vs es src dst (fun _ => 1) x.w (g j) (y j) ε)
    (median : ∀ e, Sweep.Median js
      (fun j => Sketch.sample src dst x.w x.c (fun i => y j i - shift j) e - estimate e)) :
    ∃ b : Observed.Batch vs es src dst x estimate,
      b.probes = js ∧ b.g = g ∧ b.y = y ∧ b.τ = τ := by
  have shot := fun j => box_solve G np mp box (solver j) (size j) nn tol lo hi
  let r := fun j => Classical.choose (shot j)
  have raw (j) := (Classical.choose_spec (shot j)).1
  have err (j) := (Classical.choose_spec (shot j)).2.1
  exact ⟨⟨js,g,y,r,shift,τ,tol,(probe np mp box).2 τ tol small,raw,err,median⟩,rfl,rfl,rfl,rfl⟩

end UniformCut.SDD
