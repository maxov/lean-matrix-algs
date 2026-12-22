/-
Uniform bounds for the linear systems and the precision test.
Only the ratio of the clipped capacities matters. The scale t cancels even
when the incumbent and the prices depend on every earlier call.
-/
import Algorithms.Cut.Uniform.Analysis.Theory.Final

noncomputable section
namespace UniformCut.Conditioning
open CutCertificate Sides RealCut

variable {V E J : Type} [DecidableEq V]
  {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ} {t : ℝ}
  {F X : Side ℝ vs} {lam load : E → ℝ} {x : Walk V E ℝ}

def spread (n m : ℝ) := 2*m*n^6
def cDen (n m : ℝ) := spread n m * m
def cMax (n m : ℝ) := 12*n * spread n m * n
def aDen (n m : ℝ) := 2*n * (cDen n m)^2
def aMax (n m : ℝ) := 4*m * (cMax n m)^2
def wDen (n m : ℝ) := 8*m * aDen n m
def wMax (n m : ℝ) := 4 * aMax n m
def probeDen (n m : ℝ) := wMax n m * cDen n m

def raw (vs : List V) (c lam : E → ℝ) (e : E) : ℝ :=
  c e ^ 2 / (ell vs * lam e)

omit [DecidableEq V] in
theorem logarithms (hn : 2 ≤ vs.length) :
    1 / 2 ≤ ell vs ∧ ell vs ≤ 2 * count ℝ vs ∧
    1 ≤ 2 * factor vs ∧ 2 * factor vs ≤ 12 * count ℝ vs := by
  have n : (2:ℝ) ≤ vs.length := by exact_mod_cast hn
  have hp : 0 < 2 * (vs.length : ℝ) := by linarith
  have lo := Real.one_sub_inv_le_log_of_pos hp
  have hi := Real.log_le_sub_one_of_pos hp
  have inv : (2 * (vs.length:ℝ))⁻¹ ≤ (1:ℝ)/2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  have b : 1/2 ≤ ell vs := by unfold ell; linarith
  have rt := Real.sq_sqrt (show 0 ≤ ell vs by linarith)
  rw [count,count_list]
  refine ⟨b, by unfold ell; linarith, (bounds vs hn).2, ?_⟩
  unfold factor
  change ell vs ≤ _ at hi
  nlinarith [sq_nonneg (2 * (vs.length:ℝ) - 1)]

/-- The clipped boundary of any incumbent is within polynomial multiples of
    every clipped edge capacity, in both directions. -/
theorem boundary (G : Graph vs es src dst) (conn : Network.Connected es src dst)
    (cert : Clipping.Certificate vs es src dst u t F) (S : Side ℝ vs) (e : E) :
    let n := count ℝ vs
    let m := count ℝ es
    let c := Clipping.clip vs es t u
    c e ≤ spread n m * cost es c src dst S.val ∧
    cost es c src dst S.val ≤ cDen n m * c e := by
  let c := Clipping.clip vs es t u
  have cp : ∀ j, 0 < c j := Clipping.positive cert
  let pay (j : E) := mag (Current.incidence src dst S.val j) * c j
  have nn : ∀ j, 0 ≤ pay j := fun j => mul_nonneg (Current.mag_nonneg _) (cp j).le
  constructor
  · obtain ⟨f,mem,cross⟩ := Sides.crossing G conn S
    have bit : mag (Current.incidence src dst S.val f) = (1:ℝ) := by
      unfold Current.incidence Current.indicator mag
      split <;> split <;> split <;> grind
    have lower : c f ≤ cost es c src dst S.val := by
      have h := CutCertificate.term_le_total es pay nn f mem
      rw [show pay f = c f by unfold pay; rw [bit,one_mul]] at h
      exact h
    have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
    exact (Clipping.ratio cert e f).trans (mul_le_mul_of_nonneg_left lower (by positivity))
  · have le (j) : pay j ≤ spread (count ℝ vs) (count ℝ es) * c e := by
      have bit : mag (Current.incidence src dst S.val j) ≤ (1:ℝ) := by
        unfold Current.incidence Current.indicator mag
        split <;> split <;> split <;> grind
      exact (mul_le_of_le_one_left (cp j).le bit).trans (Clipping.ratio cert j e)
    have h := total_mono es le
    rw [total_const] at h
    change total es pay ≤ _ * c e
    refine h.trans_eq ?_
    unfold cDen count
    ring

/-- Since the scale is fixed by an actual nontrivial cut, the input
    capacities to each call remain polynomially bounded. -/
theorem capacities (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (S : Side ℝ vs) {c : E → ℝ}
    (scale : ∀ e, value vs es (Clipping.clip vs es t u) src dst S * c e =
       2 * factor vs * Clipping.clip vs es t u e) (e : E) :
    (cDen (count ℝ vs) (count ℝ es))⁻¹ ≤ c e ∧
    c e ≤ cMax (count ℝ vs) (count ℝ es) := by
  let z := Clipping.clip vs es t u
  let C := cost es z src dst S.val
  let H := value vs es z src dst S
  have hp : 0 < H := value_pos G conn (Clipping.positive cert) S
  have pos : 0 < z e := Clipping.positive cert e
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices S)
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  have den : 0 < cDen (count ℝ vs) (count ℝ es) := by unfold cDen spread; positivity
  have sp : 0 < spread (count ℝ vs) (count ℝ es) := by unfold spread; positivity
  have hb : C = H * bal ℝ vs S.val := (value_mul es z src dst S).symm
  obtain ⟨low,high⟩ := boundary G conn cert S e
  obtain ⟨_,_,ap,am⟩ := logarithms n
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [scale, ← div_eq_mul_inv, div_le_iff₀ den]
    calc
      H ≤ C := by rw [hb]; exact le_mul_of_one_le_right hp.le (Clipping.balance_one G S)
      _ ≤ cDen (count ℝ vs) (count ℝ es) * z e := high
      _ ≤ (2 * factor vs * z e) * cDen (count ℝ vs) (count ℝ es) := by
        rw [mul_comm (cDen _ _)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pos.le ap) den.le
  · have hc : C ≤ H * count ℝ vs := by
      rw [hb]
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith [bal_le_left ℝ vs S.val, bal_le_right ℝ vs S.val,S.property.2]
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [scale]
    calc
      2 * factor vs * z e ≤ 12 * count ℝ vs * z e :=
        mul_le_mul_of_nonneg_right am pos.le
      _ ≤ 12 * count ℝ vs * (spread (count ℝ vs) (count ℝ es) * (H * count ℝ vs)) :=
        mul_le_mul_of_nonneg_left (low.trans (mul_le_mul_of_nonneg_left hc sp.le)) (by positivity)
      _ = H * cMax (count ℝ vs) (count ℝ es) := by unfold cMax; ring

omit [DecidableEq V] in
/-- The price floor comes from the implementation's uniform half. -/
theorem price_box {js : List J} {q : J → E → ℝ} {w p : J → ℝ}
    (G : Graph vs es src dst) (mp : 0 < count ℝ es)
    (ne : js ≠ []) (wp : ∀ j, 0 < w j)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (norm : ∀ j, w j = total js w * p j)
    (price : ∀ e, 2 * lam e = uniform es e + total js (fun j => p j * q j e)) :
    total es lam = 1 ∧ ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e ∧ lam e ≤ 1 := by
  have ws := Weights.positive_sum ne wp
  have pp (j : J) : 0 ≤ p j := by
    have := wp j
    rw [norm] at this
    exact (pos_of_mul_pos_right this ws.le).le
  have pu : total js p = 1 := by
    have eq := congrArg (total js) (funext norm)
    rw [total_scale] at eq
    exact mul_left_cancel₀ ws.ne' (eq.symm.trans (mul_one _).symm)
  have ueq : uniform es = fun _ => (count ℝ es)⁻¹ := by
    unfold uniform count
    rw [count_list]
  have units : total es (uniform es) = 1 := by
    rw [ueq,total_const]
    exact inv_mul_cancel₀ mp.ne'
  have up : ∀ e, 0 ≤ uniform es e := by
    rw [ueq]
    intro _
    exact (inv_pos.mpr mp).le
  obtain ⟨lunit,ln,_⟩ := Pricing.half_price es js q p _ lam up units qp qu pp pu price
  refine ⟨lunit,?_⟩
  intro e
  constructor
  · have ll := CutCertificate.total_nonneg js _ (fun j => mul_nonneg (pp j) (qp j e))
    have eq := price e
    rw [ueq] at eq
    rw [mul_inv_rev]
    linarith
  · exact (CutCertificate.term_le_total es lam ln e (G.allE e)).trans_eq lunit

theorem prices {js : List J} {q : J → E → ℝ} {w p : J → ℝ}
    (G : Graph vs es src dst) (mp : 0 < count ℝ es)
    (ne : js ≠ []) (wp : ∀ j, 0 < w j)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (call : Persistent.Call vs es src dst js q u (uniform es)
       (factor vs) (ell vs) w X p lam load x) :
    ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e ∧ lam e ≤ 1 := by
  exact (price_box G mp ne wp qp qu call.norm call.price).2

private theorem delta (G : Graph vs es src dst) (i : V) (f : V → ℝ) :
    total vs (fun j => f j * Ground.delta j i) = f i := by
  simpa only [mul_comm] using Ground.eval_delta vs i f G.ndV G.allV

/-- Price at any incident edge supplies a lower bound for the source.
    The two endpoint contributions add even across parallel edges. -/
theorem incidence_floor {w : E → ℝ} {h α β : V → ℝ} (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (inc : Ground.Incidence vs es src dst w lam h α β)
    (mp : 0 < count ℝ es) (price : ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e)
    (i : V) : (4 * count ℝ es)⁻¹ ≤ α i := by
  obtain ⟨e,he,ends⟩ := incident G conn n i
  let d := fun j => (Ground.delta j i : ℝ)
  let pay := fun f => lam f * (d (src f) + d (dst f))
  have dn (j) : 0 ≤ d j := by unfold d Ground.delta; split <;> norm_num
  have lp (a) : 0 ≤ lam a :=
    le_trans (by positivity : (0:ℝ) ≤ (2*count ℝ es)⁻¹) (price a)
  have pn (a) : 0 ≤ pay a := mul_nonneg (lp a) (add_nonneg (dn _) (dn _))
  have de : 1 ≤ d (src e) + d (dst e) := by
    have di : d i = 1 := by simp [d,Ground.delta]
    rcases ends with h|h
    · rw [h,di]
      exact le_add_of_nonneg_right (dn _)
    · rw [h,di]
      exact le_add_of_nonneg_left (dn _)
  have bound : lam e ≤ total es pay :=
    (le_mul_of_one_le_right (lp e) de).trans (CutCertificate.term_le_total es pay pn e he)
  have eq : total es pay = 2*α i :=
    (inc.price d).trans (congrArg (fun z => 2*z) (delta G i α))
  rw [eq] at bound
  have h := price e
  rw [mul_inv_rev] at h ⊢
  linarith

/-- A minimum principle supplies a uniform lower bound directly from Valid.
    No assumptions on how the occupation was computed are needed. -/
theorem occupation (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (v : Valid vs es src dst (ell vs) lam load x)
    (mp : 0 < count ℝ es) (price : ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e)
    (j : V) : (8 * count ℝ es)⁻¹ ≤ x.h j ∧ x.h j ≤ 2 := by
  have ne : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨i,_,least⟩ := Start.minimum vs x.h ne
  have mn (a) := least a (G.allV a)
  let d := fun z => (Ground.delta z i : ℝ)
  let term := fun e => x.w e * (x.h (src e) - x.h (dst e)) * (d (src e) - d (dst e))
  have h (e : E) : term e ≤ 0 := by
    unfold term d Ground.delta
    have p := (v.ratePos e).le
    by_cases a : src e = i <;> by_cases b : dst e = i
    · simp [a,b]
    · rw [ite_eq_left a, ite_eq_right b, sub_zero, mul_one,a]
      exact mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr (mn _))
    · rw [ite_eq_right a, ite_eq_left b,b,zero_sub,mul_neg,mul_one,neg_nonpos]
      exact mul_nonneg p (sub_nonneg.mpr (mn _))
    · simp [a,b]
  have sum := total_mono es h
  rw [total_zero es _ (fun _ => rfl)] at sum
  have eq : x.beta i = x.h i + total es term := by
    have fe := v.incidence.balance d
    unfold d at fe
    rw [delta G,delta G] at fe
    exact fe
  have alpha := incidence_floor G n conn v.incidence mp price i
  have beta := v.dominates i
  constructor
  · rw [mul_inv_rev] at alpha ⊢
    linarith [mn j]
  · exact (CutCertificate.term_le_total vs x.h (fun a => (v.occupation a).le) j (G.allV j)).trans v.mass

/-- Conversion to the two linear-system edge coefficients. -/
private theorem raw_box {n m c l lam' : ℝ}
    (np : 0 < n) (mp : 0 < m)
    (cb : (cDen n m)⁻¹ ≤ c ∧ c ≤ cMax n m)
    (lb : 1/2 ≤ l ∧ l ≤ 2*n)
    (lp : (2*m)⁻¹ ≤ lam' ∧ lam' ≤ 1) :
    (aDen n m)⁻¹ ≤ c^2 / (l*lam') ∧ c^2 / (l*lam') ≤ aMax n m := by
  have ld : 0 < l := by linarith [lb.1]
  have lf : 0 < lam' := lt_of_lt_of_le (by positivity) lp.1
  have dp : 0 < cDen n m := by unfold cDen spread; positivity
  have cp : 0 < c := lt_of_lt_of_le (by positivity) cb.1
  have hi : l*lam' ≤ 2*n := (mul_le_of_le_one_right ld.le lp.2).trans lb.2
  have lo : (4*m)⁻¹ ≤ l*lam' := by
    have h := mul_le_mul lb.1 lp.1 (by positivity) ld.le
    rw [mul_inv_rev] at h ⊢
    linarith
  constructor
  · rw [aDen,mul_inv_rev,← div_eq_mul_inv,← inv_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) cb.1 2)
      (mul_pos ld lf) hi
  · calc
      _ ≤ cMax n m ^ 2 / (4*m)⁻¹ :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ cp.le cb.2 2) (by positivity) lo
      _ = aMax n m := by rw [div_inv_eq_mul,aMax,mul_comm]

private theorem w_box {n m a w h₁ h₂ : ℝ}
    (np : 0 < n) (mp : 0 < m)
    (ab : (aDen n m)⁻¹ ≤ a ∧ a ≤ aMax n m)
    (hb₁ : (8*m)⁻¹ ≤ h₁ ∧ h₁ ≤ 2)
    (hb₂ : (8*m)⁻¹ ≤ h₂ ∧ h₂ ≤ 2)
    (eq : w = a * (h₁ + h₂)) :
    (wDen n m)⁻¹ ≤ w ∧ w ≤ wMax n m := by
  have den : 0 < aDen n m := by unfold aDen cDen spread; positivity
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ab.1
  have hp : 0 < h₂ := lt_of_lt_of_le (by positivity) hb₂.1
  have add : (8*m)⁻¹ ≤ h₁ + h₂ := hb₁.1.trans (le_add_of_nonneg_right hp.le)
  rw [eq]
  constructor
  · rw [wDen,mul_inv_rev]
    exact mul_le_mul ab.1 add (by positivity) ap.le
  · unfold wMax
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul ab.2 (by linarith [hb₁.2,hb₂.2]) (le_trans (by positivity) add) (ap.le.trans ab.2)

/-- All denominators are polynomials in the two graph sizes. -/
structure Box (vs : List V) (es : List E) (x : Walk V E ℝ) (lam : E → ℝ) : Prop where
  edge : ∀ e, (cDen (count ℝ vs) (count ℝ es))⁻¹ ≤ x.c e ∧
    x.c e ≤ cMax (count ℝ vs) (count ℝ es)
  price : ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e ∧ lam e ≤ 1
  source : ∀ i, (4 * count ℝ es)⁻¹ ≤ x.alpha i
  occupation : ∀ i, (8 * count ℝ es)⁻¹ ≤ x.h i ∧ x.h i ≤ 2
  rates : ∀ e, (aDen (count ℝ vs) (count ℝ es))⁻¹ ≤ raw vs x.c lam e ∧
    raw vs x.c lam e ≤ aMax (count ℝ vs) (count ℝ es)
  walk : ∀ e, (wDen (count ℝ vs) (count ℝ es))⁻¹ ≤ x.w e ∧
    x.w e ≤ wMax (count ℝ vs) (count ℝ es)

theorem of_call {js : List J} {q : J → E → ℝ} {w p : J → ℝ}
    (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (ne : js ≠ []) (wp : ∀ j, 0 < w j)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (call : Persistent.Call vs es src dst js q (Clipping.clip vs es t u) (uniform es)
       (factor vs) (ell vs) w X p lam load x) : Box vs es x lam := by
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  have h := prices G mp ne wp qp qu call
  have cap := capacities G n conn cert X call.scale
  have occ := occupation G n conn call.valid mp (fun e => (h e).1)
  have source := incidence_floor G n conn call.valid.incidence mp (fun e => (h e).1)
  obtain ⟨ll,lu,_,_⟩ := logarithms n
  have a := fun e => raw_box np mp (cap e) ⟨ll,lu⟩ (h e)
  refine ⟨cap,h,source,occ,a,?_⟩
  intro e
  refine w_box np mp (a e) (occ (src e)) (occ (dst e)) ?_
  have lm : 0 < lam e := lt_of_lt_of_le (by positivity) (h e).1
  have el : 0 < ell vs := by linarith
  rw [div_mul_eq_mul_div,eq_div_iff (mul_pos el lm).ne',mul_comm (x.w e),pow_two]
  exact (call.valid.rate e).symm

omit [DecidableEq V] in
/-- One inverse-polynomial absolute tolerance works for every probe edge. -/
theorem probe (np : 0 < count ℝ vs) (mp : 0 < count ℝ es)
    (b : Box vs es x lam) :
    0 < (probeDen (count ℝ vs) (count ℝ es))⁻¹ ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ (probeDen (count ℝ vs) (count ℝ es))⁻¹ →
      ∀ e, x.w e * τ ≤ x.c e := by
  have d : 0 < cDen (count ℝ vs) (count ℝ es) := by unfold cDen spread; positivity
  have z : 0 < wMax (count ℝ vs) (count ℝ es) := by unfold wMax aMax cMax spread; positivity
  unfold probeDen
  refine ⟨by positivity, ?_⟩
  intro τ pos le e
  apply le_trans (mul_le_mul (b.walk e).2 le pos z.le)
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ z.ne',one_mul]
  exact (b.edge e).1

/-- The actual endpoint averaging in the algorithm meets the same bound
    before we have run any linear solve. -/
theorem degree_floor {α : V → ℝ} (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst)
    (mp : 0 < count ℝ es) (price : ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e)
    (degree : ∀ i, total vs (Ground.adj es src dst lam i) = 2 * α i) (i : V) :
    (4 * count ℝ es)⁻¹ ≤ α i := by
  have inc := Ground.incidence_of_adj vs es src dst lam lam α α
    (fun i => α i + Rates.lap vs (Ground.adj es src dst lam) α i)
    G.ndV G.allV degree (fun _ => rfl)
  exact incidence_floor G n conn inc mp price i

theorem raw_rates (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (S : Side ℝ vs) {c : E → ℝ}
    (scale : ∀ e, value vs es (Clipping.clip vs es t u) src dst S * c e =
       2 * factor vs * Clipping.clip vs es t u e)
    (price : ∀ e, (2 * count ℝ es)⁻¹ ≤ lam e ∧ lam e ≤ 1) (e : E) :
    (aDen (count ℝ vs) (count ℝ es))⁻¹ ≤ raw vs c lam e ∧
    raw vs c lam e ≤ aMax (count ℝ vs) (count ℝ es) := by
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  obtain ⟨ll,lu,_,_⟩ := logarithms n
  exact raw_box np mp (capacities G n conn cert S scale e) ⟨ll,lu⟩ (price e)

/-- The numerical scale interval on page 23, including the case when an
    edge clipped from above crosses the current cut. -/
theorem scale_interval (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (hu : ∀ e, 0 < u e) (S : Side ℝ vs) :
    let N := count ℝ vs
    let M := count ℝ es
    let s := value vs es (Clipping.clip vs es t u) src dst S / (2 * factor vs)
    t / (factor vs * N) ≤ s ∧ s ≤ 2 * M^2 * N * t := by
  let Y := Clipping.choose vs es src dst u S F
  let z := Clipping.clip vs es t u
  let H := value vs es z src dst S
  have hp : 0 < H := value_pos G conn (Clipping.positive cert) S
  have hp' : 0 < value vs es u src dst Y := value_pos G conn hu Y
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices S)
  have ap := (bounds vs n).1.apos
  have ap2 := (bounds vs n).2
  have bal_le : 2 * bal ℝ vs Y.val ≤ count ℝ vs := by
    linarith [bal_le_left ℝ vs Y.val,bal_le_right ℝ vs Y.val]
  have lo : 2*t ≤ H * count ℝ vs := by
    calc
      2*t ≤ 2 * cost es u src dst Y.val := mul_le_mul_of_nonneg_left
        (cert.threshold Y) (by norm_num)
      _ = value vs es u src dst Y * (2 * bal ℝ vs Y.val) := by
        rw [← value_mul es u src dst Y]; ring
      _ ≤ value vs es u src dst Y * count ℝ vs := mul_le_mul_of_nonneg_left bal_le hp'.le
      _ ≤ H * count ℝ vs := mul_le_mul_of_nonneg_right (Clipping.candidate G cert S) np.le
  have hq (j : E) : mag (Current.incidence src dst S.val j) * z j ≤ Clipping.ceiling vs es t := by
    have bit : mag (Current.incidence src dst S.val j) ≤ (1:ℝ) := by
      unfold Current.incidence Current.indicator mag
      split <;> split <;> split <;> grind
    exact (mul_le_of_le_one_left (Clipping.positive cert j).le bit).trans (Clipping.range cert j).2
  have total := total_mono es hq
  rw [total_const] at total
  have hi : H ≤ 2 * count ℝ es ^ 2 * count ℝ vs * t := by
    calc
      H ≤ H * bal ℝ vs S.val :=
        le_mul_of_one_le_right hp.le (Clipping.balance_one G S)
      _ = cost es z src dst S.val := value_mul es z src dst S
      _ ≤ Clipping.ceiling vs es t * count ℝ es := total
      _ = 2 * count ℝ es ^ 2 * count ℝ vs * t := by unfold Clipping.ceiling; ring
  constructor
  · apply (div_le_div_iff₀ (mul_pos ap np) (by positivity : 0 < 2 * factor vs)).mpr
    change t * (2 * factor vs) ≤ H * (factor vs * count ℝ vs)
    linarith [mul_le_mul_of_nonneg_left lo ap.le]
  · exact (div_le_self hp.le ap2).trans hi

end UniformCut.Conditioning
