/-
A common relative energy accuracy for all three kinds of linear solve.
We keep the right-hand-side exponent explicit, so this calculation can
be combined with different tail and truncation estimates.
-/
import Applications.Cut.Uniform.Rounding.Theory.Conditioning
import Applications.Cut.Uniform.Solver.Theory.SDD
import Applications.Cut.Uniform.Complexity.Theory.ScheduleCost

noncomputable section
namespace UniformCut.Conditioning
open RealCut Sides

/-- Coarse monomial bounds after parallel-edge merging. -/
theorem monomial {n m : ℝ} (hn : 2 ≤ n) (mp : 0 ≤ m) (density : m ≤ n^2) :
    cDen n m ≤ n^11 ∧ cMax n m ≤ n^15 ∧ aDen n m ≤ n^24 ∧ aMax n m ≤ n^34 ∧
    wDen n m ≤ n^29 ∧ wMax n m ≤ n^36 ∧ probeDen n m ≤ n^47 := by
  have np : 0 < n := by linarith
  have four : 4 ≤ n^2 := by nlinarith
  have eight : 8 ≤ n^3 := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hn 3)
  have twelve : 12 ≤ n^4 := by
    exact (by norm_num : (12:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hn 4)
  have sp : 0 ≤ spread n m := by unfold spread; positivity
  have sb : spread n m ≤ n^9 := by
    calc
      2 * m * n^6 ≤ n * n^2 * n^6 := by gcongr
      _ = n^9 := by ring
  have dn : 0 ≤ cDen n m := by unfold cDen; positivity
  have cn : 0 ≤ cMax n m := by unfold cMax; positivity
  have d : cDen n m ≤ n^11 := by
    calc
      spread n m * m ≤ n^9 * n^2 := by gcongr
      _ = n^11 := by ring
  have c : cMax n m ≤ n^15 := by
    calc
      12*n*spread n m*n ≤ n^4*n*n^9*n := by gcongr
      _ = n^15 := by ring
  have ad : aDen n m ≤ n^24 := by
    calc
      2*n*(cDen n m)^2 ≤ n*n*(n^11)^2 := by gcongr
      _ = n^24 := by ring
  have ac : aMax n m ≤ n^34 := by
    calc
      4*m*(cMax n m)^2 ≤ n^2*n^2*(n^15)^2 := by gcongr
      _ = n^34 := by ring
  have an : 0 ≤ aDen n m := by unfold aDen; positivity
  have ap : 0 ≤ aMax n m := by unfold aMax; positivity
  have wn : 0 ≤ wMax n m := by unfold wMax; positivity
  have wd : wDen n m ≤ n^29 := by
    calc
      8*m*aDen n m ≤ n^3*n^2*n^24 := by gcongr
      _ = n^29 := by ring
  have wc : wMax n m ≤ n^36 := by
    calc
      4*aMax n m ≤ n^2*n^34 := by gcongr
      _ = n^36 := by ring
  refine ⟨d,c,ad,ac,wd,wc,?_⟩
  calc
    wMax n m * cDen n m ≤ n^36*n^11 := by gcongr
    _ = n^47 := by ring

variable {V E : Type}

private theorem add_one {R x : ℝ} {k : ℕ} (hR : 2 ≤ R) (hx : x ≤ R^k) :
    1 + x ≤ R^(k+1) := by
  have h : 1 ≤ R^k := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

/-- A coefficient bound gives a uniform precision loss when converting
    relative energy error to an absolute Euclidean residual guarantee. -/
theorem sdd {R D W B τ : ℝ} {b r : ℕ} (es : List E) (hR : 2 ≤ R)
    (hm : (es.length:ℝ) ≤ R^2) (d0 : 0 ≤ D) (d : D ≤ R^5)
    (w0 : 0 ≤ W) (w : W ≤ R^36) (bn : 0 ≤ B) (size : B ≤ R^b)
    (target : (R^r)⁻¹ ≤ τ) :
    (R^(r + (44+b)))⁻¹ ≤ SDD.tolerance es 1 D W B τ := by
  have rp : 0 < R := by linarith
  have h : 1 ≤ R := by linarith
  have four : 4 ≤ R^2 := by nlinarith
  have top : SDD.upper es D W ≤ R^41 := by
    have step : 4*(es.length:ℝ)*W ≤ R^40 := by
      calc
        _ ≤ R^2 * R^2 * R^36 := by gcongr
        _ = R^40 := by ring
    have a := d.trans (pow_le_pow_right₀ h (by decide : 5 ≤ 40))
    unfold SDD.upper
    calc
      _ ≤ R^40 + R^40 := add_le_add a step
      _ = R^40 * 2 := by ring
      _ ≤ R^40 * R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = R^41 := by ring
  have pos : 0 < 1 + SDD.upper es D W := by unfold SDD.upper; positivity
  have loss : (1 + (1:ℝ)⁻¹) * (1 + SDD.upper es D W) * (1+B) ≤ R^(44+b) := by
    calc
      _ ≤ R * R^42 * R^(b+1) :=
        mul_le_mul (mul_le_mul (by norm_num; exact hR) (add_one hR top) pos.le rp.le)
          (add_one hR size) (by positivity) (by positivity)
      _ = R^(44+b) := by rw [pow_add, pow_succ]; ring
  unfold SDD.tolerance
  rw [pow_add,mul_inv,← div_eq_mul_inv]
  exact div_le_div₀ (le_trans (by positivity) target) target (by positivity) loss

/-- Let p cover the input bit width, and bound the Euclidean norms of
    the resolvent right-hand sides by 2^(p*b). Use a common accuracy of
    (92+b)*p bits for all the linear systems. -/
def solverBits (p b : ℕ) := p * (92+b)
def accuracy (p b : ℕ) := ((2:ℝ)^solverBits p b)⁻¹
def absolute (p : ℕ) := ((2:ℝ)^(p*48))⁻¹

theorem bit_bounds_with_slack {vs : List V} {es : List E} {p b : ℕ} {B : ℝ}
    (hn : 2 ≤ vs.length) (mp : 0 < count ℝ es)
    (density : count ℝ es ≤ (count ℝ vs)^2) (room : Work.bits vs.length ≤ p)
    (bn : 0 ≤ B) (size : B ≤ (2:ℝ)^(p*b)) :
    let n := count ℝ vs
    let m := count ℝ es
    let q := (8*m)⁻¹
    0 < accuracy p b ∧ 0 < absolute p ∧
      2 * absolute p ≤ ((2:ℝ)^(7*p+3))⁻¹ ∧
      2 * absolute p ≤ (probeDen n m)⁻¹ ∧
      2 * accuracy p b ≤ SDD.tolerance es 1 q⁻¹ (aMax n m) 1 (q / (2*iters vs)) ∧
      accuracy p b ≤ SDD.tolerance es 1 1 (wMax n m) B (absolute p) := by
  let n := count ℝ vs
  let m := count ℝ es
  let R := (2:ℝ)^p
  have n2 : 2 ≤ n := by unfold n count; rw [count_list]; exact_mod_cast hn
  have np : 0 < n := by linarith
  have mn : 0 < m := mp
  have hp := (Work.bits_pos vs.length).trans_le room
  have nR : n ≤ R := by
    unfold n count R
    rw [count_list]
    exact_mod_cast (Work.width vs.length).le.trans (Nat.pow_le_pow_right (by decide) room)
  have hR := n2.trans nR
  have rp : 0 < R := by positivity
  have r1 : 1 ≤ R := by linarith
  have mR : m ≤ R^2 := density.trans (pow_le_pow_left₀ np.le nR 2)
  have len : (es.length:ℝ) ≤ R^2 := by rw [← count_list]; exact mR
  obtain ⟨_,_,_,ac,_,wc,pd⟩ := monomial n2 mn.le density
  have a36 : aMax n m ≤ R^36 :=
    (ac.trans (pow_le_pow_left₀ np.le nR 34)).trans (pow_le_pow_right₀ r1 (by decide))
  have w36 : wMax n m ≤ R^36 := wc.trans (pow_le_pow_left₀ np.le nR 36)
  have p47 : probeDen n m ≤ R^47 := pd.trans (pow_le_pow_left₀ np.le nR 47)
  have pr : 0 < probeDen n m := by
    unfold probeDen wMax aMax cMax cDen spread
    positivity
  have q5 : 8*m ≤ R^5 := by
    calc
      _ ≤ R^3 * R^2 := mul_le_mul ((by norm_num : (8:ℝ) ≤ 2^3).trans
        (pow_le_pow_left₀ (by norm_num) hR 3)) mR mn.le (by positivity)
      _ = _ := by ring
  have it : (iters vs:ℝ) ≤ R := by
    unfold R
    exact_mod_cast ((Work.rate_calls vs).trans room).trans (Nat.lt_two_pow_self (n := p)).le
  have itp : 0 < (iters vs:ℝ) := by
    exact_mod_cast (show 0 < iters vs by unfold iters; omega)
  have rt : (R^47)⁻¹ ≤ (8*m)⁻¹ / (2*iters vs) := by
    rw [div_eq_mul_inv,← mul_inv]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ R^5 * (R * R) := mul_le_mul q5 (mul_le_mul hR it itp.le rp.le)
        (by positivity) (by positivity)
      _ = R^7 := by ring
      _ ≤ R^47 := pow_le_pow_right₀ r1 (by decide)
  have an : 0 ≤ aMax n m := by unfold aMax cMax spread; positivity
  have wn : 0 ≤ wMax n m := by unfold wMax; positivity
  have id : accuracy p b = (R^(48+(44+b)))⁻¹ := by
    unfold accuracy solverBits R
    rw [← pow_mul, ← Nat.add_assoc]
  have ab : absolute p = (R^48)⁻¹ := by unfold absolute R; rw [pow_mul]
  have one : 1 ≤ R^b := one_le_pow₀ r1
  have half : 2 * absolute p ≤ (R^47)⁻¹ := by
    rw [ab,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (48:ℕ) = 47+1 by decide, pow_succ R 47, ← mul_assoc,inv_mul_cancel₀ (by positivity), one_mul]
    exact hR
  dsimp only
  refine ⟨by unfold accuracy; positivity,by unfold absolute; positivity,?_,?_,?_,?_⟩
  · refine half.trans ?_
    unfold R
    rw [← pow_mul]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact half.trans ((inv_le_inv₀ (by positivity) pr).mpr p47)
  · rw [id, inv_inv]
    refine le_trans ?_ (sdd es hR len (by positivity) q5 an a36 zero_le_one one rt)
    rw [show 48+(44+b) = 47+(44+b)+1 by omega,pow_succ,mul_inv]
    calc
      _ ≤ R * ((R^(47+(44+b)))⁻¹ * R⁻¹) := by gcongr
      _ = _ := by field_simp
  · rw [id,ab]
    exact sdd es hR len zero_le_one (one_le_pow₀ r1) wn w36 bn
      (by rw [pow_mul] at size; exact size) le_rfl

theorem bit_bounds {vs : List V} {es : List E} {p b : ℕ} {B : ℝ}
    (hn : 2 ≤ vs.length) (mp : 0 < count ℝ es)
    (density : count ℝ es ≤ (count ℝ vs)^2) (room : Work.bits vs.length ≤ p)
    (bn : 0 ≤ B) (size : B ≤ (2:ℝ)^(p*b)) :
    let n := count ℝ vs
    let m := count ℝ es
    let q := (8*m)⁻¹
    0 < accuracy p b ∧ 0 < absolute p ∧
      2 * absolute p ≤ ((2:ℝ)^(7*p+3))⁻¹ ∧
      2 * absolute p ≤ (probeDen n m)⁻¹ ∧
      accuracy p b ≤ SDD.tolerance es 1 q⁻¹ (aMax n m) 1 (q / (2*iters vs)) ∧
      accuracy p b ≤ SDD.tolerance es 1 1 (wMax n m) B (absolute p) := by
  obtain ⟨a,c,d,e,f,g⟩ := bit_bounds_with_slack (b := b) hn mp density room bn size
  exact ⟨a,c,d,e,le_trans (by linarith only [a] : accuracy p b ≤ 2 * accuracy p b) f,g⟩

variable {J : Type} [DecidableEq V] {vs : List V} {es : List E}
  {src dst : E → V} {u : E → ℝ} {t : ℝ} {F X : Side ℝ vs}
  {lam c w : E → ℝ} {α : V → ℝ} {p b : ℕ}

open CutCertificate

/-- From the actual mixed prices, normalization, and approximate rate
    solves to a legal Call. The residual signs and all positivity checks
    follow from the single relative energy accuracy requested here. -/
theorem certify_call {js : List J} {Q : J → E → ℝ} {weights shares : J → ℝ}
    (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (ne : js ≠ []) (wp : ∀ j, 0 < weights j)
    (qp : ∀ j e, 0 ≤ Q j e) (qu : ∀ j, total es (Q j) = 1)
    (norm : ∀ j, weights j = total js weights * shares j)
    (price : ∀ e, 2 * lam e = uniform es e + total js (fun j => shares j * Q j e))
    (scale : ∀ e, value vs es (Clipping.clip vs es t u) src dst X * c e =
       2 * factor vs * Clipping.clip vs es t u e)
    (degree : ∀ i, total vs (Ground.adj es src dst lam i) = 2 * α i)
    (room : Work.bits vs.length ≤ p) (h y : ℕ → V → ℝ) (init : h 0 = fun _ => 1)
    (root : ∀ r, r < iters vs → ∀ i, h (r+1) i = Real.sqrt (y r i))
    (solver : ∀ r, r < iters vs → SDD.Approx vs es src dst (fun i => (h r i)⁻¹)
      (raw vs c lam) (SDD.target (iters vs) r α) (y r) (accuracy p b))
    (rate : ∀ e, w e = raw vs c lam e * (h (iters vs) (src e) + h (iters vs) (dst e))) :
    ∃ (β : V → ℝ) (tv load : E → ℝ) (P : V → V → ℝ),
      Persistent.Call vs es src dst js Q (Clipping.clip vs es t u) (uniform es)
        (factor vs) (ell vs) weights X shares lam load ⟨c,w,tv,h (iters vs),α,β,P⟩ := by
  let q := (8 * count ℝ es)⁻¹
  let a := raw vs c lam
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have m := Clipping.edges cert
  have mp := zero_lt_one.trans_le m
  have hq : 0 < q := by unfold q; positivity
  have q1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨unit,lp⟩ := price_box G mp ne wp qp qu norm price
  have floor (i) : 2*q ≤ α i := by
    have ai := degree_floor G n conn mp (fun e => (lp e).1) degree i
    unfold q
    rw [mul_inv_rev] at ai ⊢
    linarith
  have un := WalkChoice.alpha_unit vs es src dst lam α G.ndV G.allV unit degree
  have hf (i) : 0 < α i := lt_of_lt_of_le (by positivity) (floor i)
  have cp (e) : 0 < c e := lt_of_lt_of_le (by unfold cDen spread; positivity)
    (capacities G n conn cert X scale e).1
  have ar := raw_rates G n conn cert X scale lp
  have ap (e) : 0 < a e :=
    lt_of_lt_of_le (by unfold aDen cDen spread; positivity) (ar e).1
  have wn : 0 ≤ aMax (count ℝ vs) (count ℝ es) := by unfold aMax cMax spread; positivity
  have hw := fun e => And.intro (ap e).le (ar e).2
  obtain ⟨lo,_,_,_,hi,_⟩ := bit_bounds (b := b) n mp cert.density room (B:=0)
    le_rfl (by positivity)
  obtain ⟨box,yp,trace⟩ := SDD.rate_trace G hq q1 floor un wn hw h y init root solver lo.le hi
  have err (r) (hr : r < iters vs) (i) :
      -α i ≤ Rates.residual (iters vs) r (α i) (Rates.effective vs
        (Ground.adj es src dst a) h (fun r i => (h r i)⁻¹ * y r i) r i) ∧
      Rates.residual (iters vs) r (α i) (Rates.effective vs
        (Ground.adj es src dst a) h (fun r i => (h r i)⁻¹ * y r i) r i) ≤ α i := by
    have eq : Rates.sqv (h (r+1)) = y r := by
      funext j
      rw [Rates.sqv, root r hr, Real.mul_self_sqrt (yp r hr j).le]
    unfold Rates.effective
    rw [eq]
    exact (SDD.rate G hr hq floor un (box r hr.le) wn hw (solver r hr) lo.le hi).2 i
  have eq (e) : c e*c e = ell vs * lam e * a e := by
    have pe := (bounds vs n).1.ellpos
    have pl : 0 < lam e := lt_of_lt_of_le (by positivity) (lp e).1
    unfold a raw
    rw [mul_div_cancel₀ _ (mul_pos pe pl).ne',sq]
  have enough : total vs (fun _ => (1:ℝ)) ≤ (2:ℝ)^(2^(iters vs):ℕ) := by
    rw [count_list]
    exact le_trans (Nat.find_spec (iter_exists vs)) (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by decide) (le_max_right 1 _)))
  obtain ⟨β,tv,load,P,v⟩ := WalkChoice.valid vs es src dst c a w lam α (ell vs)
    (iters vs) h _ G conn cp ap unit degree hf eq init trace.root trace.diag err enough rate
  refine ⟨β,tv,load,P,norm,price,scale,v,?_⟩
  intro e
  have tvn : 0 ≤ tv e := by
    have htv : 2 * tv e = total vs (fun i => mag (P (dst e) i - P (src e) i)) := v.variation e
    have := CutCertificate.total_nonneg vs (fun i => mag (P (dst e) i - P (src e) i))
      (fun _ => Current.mag_nonneg _)
    linarith
  have eq' : c e * load e = w e * tv e := v.loads e
  have wp' : 0 < w e := v.ratePos e
  exact nonneg_of_mul_nonneg_right (eq'.symm ▸ mul_nonneg wp'.le tvn) (cp e)

open Spectral

/-- The same accuracy for all inverse applications. The factor two leaves
    half the absolute residual budget for error in the right-hand side. -/
theorem certify_resolvent {x : Walk V E ℝ} {B : ℝ}
    (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (cert : Clipping.Certificate vs es src dst u t F) (bounds : Box vs es x lam)
    (room : Work.bits vs.length ≤ p)
    (bn : 0 ≤ B) (size : B ≤ (2:ℝ)^(p*b)) (rhs y : V → ℝ)
    (rb : dot vs rhs rhs ≤ B^2)
    (solve : SDD.Approx vs es src dst (fun _ => 1) x.w rhs y (accuracy p b)) :
    2 * absolute p ≤ ((2:ℝ)^(7*p+3))⁻¹ ∧
    (∀ e, x.w e * (2 * absolute p) ≤ x.c e) ∧
    ∃ r : V → ℝ, (∀ i, system vs es src dst x.w y i = rhs i + r i) ∧
      dot vs r r ≤ absolute p * absolute p := by
  have np := zero_lt_one.trans_le (Clipping.vertices F)
  have mp := zero_lt_one.trans_le (Clipping.edges cert)
  have wn : 0 ≤ wMax (count ℝ vs) (count ℝ es) := by
    unfold wMax aMax cMax spread
    positivity
  have dn : 0 < wDen (count ℝ vs) (count ℝ es) := by
    unfold wDen aDen cDen spread
    positivity
  have hw (e : E) : 0 ≤ x.w e ∧ x.w e ≤ wMax (count ℝ vs) (count ℝ es) :=
    ⟨le_trans (by positivity) (bounds.walk e).1, (bounds.walk e).2⟩
  obtain ⟨lo,ap,tol,edge,_,hi⟩ := bit_bounds n mp cert.density room bn size
  obtain ⟨r,eq,est,_⟩ := SDD.resolvent G wn hw solve rb bn ap.le lo.le hi
  exact ⟨tol,(probe np mp bounds).2 _ (by positivity) edge,r,eq,est⟩

/-- A right-hand side perturbation and a solve error both of norm at most
    δ give a residual of norm at most 2δ relative to the original input. -/
theorem perturb {w : E → ℝ} {z rhs y : V → ℝ} {δ : ℝ}
    (err : dot vs (fun i => z i - rhs i) (fun i => z i - rhs i) ≤ δ*δ)
    (solve : ∃ r, (∀ i, system vs es src dst w y i = z i + r i) ∧ dot vs r r ≤ δ*δ) :
    ∃ r, (∀ i, system vs es src dst w y i = rhs i + r i) ∧ dot vs r r ≤ (2*δ)*(2*δ) := by
  obtain ⟨r,eq,h⟩ := solve
  let out := fun i => z i - rhs i + r i
  refine ⟨out,?_,?_⟩
  · intro i
    rw [eq]
    unfold out
    ring
  · have each (i) : out i * out i ≤ 2 * ((z i - rhs i) * (z i - rhs i) + r i * r i) := by
      unfold out
      nlinarith [sq_nonneg (z i - rhs i - r i)]
    have total := total_mono vs each
    rw [total_scale,total_add] at total
    unfold dot at *
    linarith

end UniformCut.Conditioning
