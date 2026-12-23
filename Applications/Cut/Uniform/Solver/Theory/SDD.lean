/-
  Energy accuracy for a sparse positive diagonal plus a Laplacian.
  The proof uses Rayleigh quotients and completing squares, without
  postulating a spectral decomposition or a condition number.
-/
import Applications.Cut.Uniform.Experiment.Theory.Observed

noncomputable section
namespace UniformCut.SDD
open Spectral CutCertificate Ground

variable {V E : Type}

def applyM [DecidableEq V] (vs : List V) (es : List E) (src dst : E → V)
    (d : V → ℝ) (w : E → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  d i * x i + Rates.lap vs (adj es src dst w) x i

/-- The symmetric bilinear form of a diagonal plus a graph Laplacian. -/
def energy (vs : List V) (es : List E) (src dst : E → V)
    (d : V → ℝ) (w : E → ℝ) (x y : V → ℝ) : ℝ :=
  total vs (fun i => d i * (x i * y i)) + form es src dst w x y

/-- Entry bounds, where L bounds the diagonal from below and D, W
    bound the diagonal and edge weights from above. -/
structure Bounds (d : V → ℝ) (w : E → ℝ) (L D W : ℝ) : Prop where
  lp : 0 < L
  dp : 0 < D
  wn : 0 ≤ W
  diagonal : ∀ i, L ≤ d i ∧ d i ≤ D
  edge : ∀ e, 0 ≤ w e ∧ w e ≤ W

def upper (es : List E) (D W : ℝ) : ℝ := D + 4 * es.length * W

variable {vs : List V} {es : List E} {src dst : E → V}
  {d : V → ℝ} {w : E → ℝ} {L D W : ℝ}

theorem Bounds.up (b : Bounds d w L D W) (es : List E) : 0 < upper es D W :=
  add_pos_of_pos_of_nonneg b.dp (mul_nonneg (by positivity) b.wn)

theorem Bounds.pos (b : Bounds d w L D W) (i : V) : 0 < d i := b.lp.trans_le (b.diagonal i).1

private theorem coordinate (g : Graph vs es src dst) (x : V → ℝ) (i : V) :
    x i * x i ≤ dot vs x x :=
  CutCertificate.term_le_total vs (fun j => x j * x j) (fun j => mul_self_nonneg (x j)) i (g.allV i)

/-- The upper bound is a coarse polynomial in the sparse input size. -/
theorem energy_bounds (g : Graph vs es src dst) (b : Bounds d w L D W) (x : V → ℝ) :
    L * dot vs x x ≤ energy vs es src dst d w x x ∧
    energy vs es src dst d w x x ≤ upper es D W * dot vs x x := by
  have dl : L * dot vs x x ≤ total vs (fun i => d i * (x i * x i)) := by
    unfold dot
    rw [← total_scale]
    exact total_mono vs (fun i => mul_le_mul_of_nonneg_right (b.diagonal i).1 (mul_self_nonneg _))
  have du : total vs (fun i => d i * (x i * x i)) ≤ D * dot vs x x := by
    unfold dot
    rw [← total_scale]
    exact total_mono vs (fun i => mul_le_mul_of_nonneg_right (b.diagonal i).2 (mul_self_nonneg _))
  have el : 0 ≤ form es src dst w x x :=
    CutCertificate.total_nonneg es _ (fun e => mul_nonneg (b.edge e).1 (mul_self_nonneg _))
  have eu : form es src dst w x x ≤ 4 * es.length * W * dot vs x x := by
    have h (e : E) : w e * ((x (src e)-x (dst e)) * (x (src e)-x (dst e))) ≤
        W * (4 * dot vs x x) := by
      apply le_trans (mul_le_mul_of_nonneg_right (b.edge e).2 (mul_self_nonneg _))
      apply mul_le_mul_of_nonneg_left _ b.wn
      nlinarith [coordinate g x (src e),coordinate g x (dst e),sq_nonneg (x (src e)+x (dst e))]
    have bound := total_mono es h
    rw [total_const,RealCut.count_list] at bound
    exact bound.trans_eq (by ring)
  unfold energy upper
  rw [add_mul]
  exact ⟨dl.trans (le_add_of_nonneg_right el), add_le_add du eu⟩

private theorem complete (vs : List V) (f : V → ℝ) (nn : ∀ i, 0 ≤ f i)
    (x y : V → ℝ) (u : ℝ) :
    2*u * total vs (fun i => f i * (x i * y i)) ≤
      u^2 * total vs (fun i => f i * (x i * x i)) + total vs (fun i => f i * (y i * y i)) := by
  rw [← total_scale, ← total_scale, ← total_add]
  apply total_mono
  intro i
  linarith only [mul_nonneg (nn i) (sq_nonneg (u * x i - y i))]

private theorem polar (vs : List V) (es : List E) (src dst : E → V)
    (b : Bounds d w L D W) (x y : V → ℝ) (u : ℝ) :
    2*u * energy vs es src dst d w x y ≤
      u^2 * energy vs es src dst d w x x + energy vs es src dst d w y y := by
  have hd := complete vs d (fun i => (b.pos i).le) x y u
  have he := complete es w (fun e => (b.edge e).1)
    (fun e => x (src e)-x (dst e)) (fun e => y (src e)-y (dst e)) u
  unfold energy form
  linarith only [hd,he]

variable [DecidableEq V]

theorem Bounds.nn (b : Bounds d w L D W) (es : List E) (src dst : E → V) (i j : V) :
    0 ≤ adj es src dst w i j := by
  apply CutCertificate.total_nonneg
  intro e
  apply mul_nonneg (b.edge e).1
  unfold delta
  split_ifs <;> norm_num

/-- The energy is computed directly from edge differences. -/
theorem weak (g : Graph vs es src dst) (d : V → ℝ) (w : E → ℝ) (x y : V → ℝ) :
    dot vs (applyM vs es src dst d w x) y = energy vs es src dst d w x y := by
  unfold dot applyM Rates.lap energy form
  simp only [add_mul, total_add, Ground.green vs es src dst w x y g.ndV g.allV, mul_assoc]

theorem invertible (g : Graph vs es src dst) (b : Bounds d w L D W) (rhs : V → ℝ) :
    ∃! x, applyM vs es src dst d w x = rhs := by
  obtain ⟨x,hx⟩ := Rates.solve vs _ d rhs g.allV g.ndV (b.nn es src dst) b.pos
  refine ⟨x,funext hx,?_⟩
  intro y hy
  exact Rates.solve_unique vs _ d y x g.allV (b.nn es src dst) b.pos
    (fun i => (congrFun hy i).trans (hx i).symm)

/-- Bounding the squared residual by the energy of the error avoids an
    extra loss of a condition number in converting solver guarantees. -/
theorem spectral (g : Graph vs es src dst) (b : Bounds d w L D W) (x : V → ℝ) :
    let y := applyM vs es src dst d w x
    L * energy vs es src dst d w x x ≤ dot vs y y ∧
    dot vs y y ≤ upper es D W * energy vs es src dst d w x x := by
  let y := applyM vs es src dst d w x
  let U := upper es D W
  have h := energy_bounds g b
  have e : dot vs y x = energy vs es src dst d w x x := weak g d w x x
  have e' : dot vs y y = energy vs es src dst d w x y := weak g d w x y
  constructor
  · have q := complete_square vs y x 1 L
    rw [e] at q
    linarith only [q,mul_le_mul_of_nonneg_left (h x).1 b.lp.le]
  · have q := polar vs es src dst b x y U
    rw [← e'] at q
    apply le_of_mul_le_mul_left _ (b.up es)
    unfold U at q
    linarith only [q,(h y).2]

theorem norm_bounds (g : Graph vs es src dst) (b : Bounds d w L D W) (x : V → ℝ) :
    let y := applyM vs es src dst d w x
    L^2 * dot vs x x ≤ dot vs y y ∧ dot vs y y ≤ (upper es D W)^2 * dot vs x x := by
  obtain ⟨l,u⟩ := spectral g b x
  obtain ⟨l',u'⟩ := energy_bounds g b x
  constructor
  · exact le_trans (by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left l' b.lp.le) l
  · exact le_trans u (by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left u' (b.up es).le)

/-- Conventional relative energy norm requirement on an approximate answer. -/
def Approx (vs : List V) (es : List E) (src dst : E → V) (d : V → ℝ) (w : E → ℝ)
    (rhs y : V → ℝ) (ε : ℝ) : Prop :=
  ∃ x, applyM vs es src dst d w x = rhs ∧
    energy vs es src dst d w (fun i => y i - x i) (fun i => y i - x i) ≤
      ε^2 * energy vs es src dst d w x x

theorem difference (vs : List V) (es : List E) (src dst : E → V) (d : V → ℝ) (w : E → ℝ)
    (x y : V → ℝ) :
    applyM vs es src dst d w (fun i => y i - x i) =
      fun i => applyM vs es src dst d w y i - applyM vs es src dst d w x i := by
  funext i
  have per (j : V) : adj es src dst w i j * ((y i - x i) - (y j - x j)) =
      adj es src dst w i j * (y i - y j) - adj es src dst w i j * (x i - x j) := by ring
  unfold applyM Rates.lap
  simp only [per,CutEntropy.total_sub]
  ring

variable {rhs y : V → ℝ} {ε τ B : ℝ}

theorem residual (g : Graph vs es src dst) (b : Bounds d w L D W)
    (solver : Approx vs es src dst d w rhs y ε) :
    let r := fun i => applyM vs es src dst d w y i - rhs i
    L * dot vs r r ≤ upper es D W * ε^2 * dot vs rhs rhs := by
  obtain ⟨x,exactSolve,err⟩ := solver
  have lh := (spectral g b x).1
  rw [exactSolve] at lh
  have uh := (spectral g b (fun i => y i - x i)).2
  rw [difference,exactSolve] at uh
  have est := uh.trans (mul_le_mul_of_nonneg_left err (b.up es).le)
  have nn := mul_nonneg (b.up es).le (sq_nonneg ε)
  exact (mul_le_mul_of_nonneg_left est b.lp.le).trans <|
    le_trans (by exact le_of_eq (show L * (_ * (_ * _)) =
      upper es D W * ε^2 * (L * energy vs es src dst d w x x) by ring))
      (mul_le_mul_of_nonneg_left lh nn)

theorem absolute (g : Graph vs es src dst) (b : Bounds d w L D W)
    (solver : Approx vs es src dst d w rhs y ε) (size : dot vs rhs rhs ≤ B^2)
    (budget : upper es D W * ε^2 * B^2 ≤ L * τ^2) :
    let r := fun i => applyM vs es src dst d w y i - rhs i
    dot vs r r ≤ τ*τ := by
  rw [←sq]
  apply le_of_mul_le_mul_left _ b.lp
  exact (residual g b solver).trans
    ((mul_le_mul_of_nonneg_left size (mul_nonneg (b.up es).le (sq_nonneg ε))).trans budget)

/-- A conservative precision choice with only products and reciprocals.
    When B, D, W and 1/L are polynomially bounded and the requested τ
    is inverse polynomial, so is this relative tolerance. -/
def tolerance (es : List E) (L D W B τ : ℝ) : ℝ :=
  τ / ((1 + L⁻¹) * (1 + upper es D W) * (1+B))

omit [DecidableEq V] in
theorem tolerance_pos (b : Bounds d w L D W) (es : List E) (nn : 0 ≤ B) (pos : 0 < τ) :
    0 < tolerance es L D W B τ := by
  have := b.lp
  have := b.up es
  unfold tolerance
  positivity

omit [DecidableEq V] in
theorem precision (b : Bounds d w L D W) (es : List E) (nn : 0 ≤ B) (_pos : 0 ≤ τ)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es L D W B τ) :
    upper es D W * ε^2 * B^2 ≤ L * τ^2 := by
  have u := b.up es
  have l := b.lp
  have size : ε * ((1 + L⁻¹) * (1 + upper es D W) * (1+B)) ≤ τ :=
    (le_div_iff₀ (by positivity)).mp hi
  have h₁ : L⁻¹ ≤ (1 + L⁻¹)^2 := by nlinarith [inv_pos.mpr l]
  have h₂ : upper es D W ≤ (1 + upper es D W)^2 := by nlinarith
  have h₃ : B^2 ≤ (1 + B)^2 := by nlinarith
  rw [← inv_mul_le_iff₀ l]
  calc
    _ = ε^2 * ((L⁻¹ * upper es D W) * B^2) := by ring
    _ ≤ ε^2 * (((1 + L⁻¹)^2 * (1 + upper es D W)^2) * (1+B)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul h₁ h₂ u.le (by positivity)) h₃ (sq_nonneg _) (by positivity))
        (sq_nonneg _)
    _ = (ε * ((1 + L⁻¹) * (1 + upper es D W) * (1+B)))^2 := by ring
    _ ≤ τ^2 := pow_le_pow_left₀ (by positivity) size 2

/-- Exact residual certificate for the operator used by both the power
    iteration and the Cauchy measurements, before any recentering. -/
theorem resolvent (g : Graph vs es src dst) (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (solver : Approx vs es src dst (fun _ => 1) w rhs y ε)
    (size : dot vs rhs rhs ≤ B^2) (nn : 0 ≤ B) (pos : 0 ≤ τ)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es 1 1 W B τ) :
    ∃ r : V → ℝ, (∀ i, system vs es src dst w y i = rhs i + r i) ∧
      dot vs r r ≤ τ*τ ∧ ∀ i, -τ ≤ r i ∧ r i ≤ τ := by
  have b : Bounds (fun _ : V => 1) w 1 1 W :=
    ⟨by norm_num,by norm_num,wn,fun _ => ⟨le_rfl,le_rfl⟩,hw⟩
  have err := absolute g b solver size (precision b es nn pos lo hi)
  refine ⟨_,?_,err,Sketch.coordinate vs _ τ pos g.allV err⟩
  intro i
  simp [system,applyM,Rates.lap]

/-- Right side at stage r, with the safety margin for residuals. -/
def target (k r : ℕ) (α : V → ℝ) (i : V) : ℝ :=
  (4 * (k:ℝ) - 2 * (r:ℝ) - 1) * α i / (4 * (k:ℝ))

variable {q : ℝ} {k r : ℕ} {α : V → ℝ}

omit [DecidableEq V] in
theorem target_size (g : Graph vs es src dst) (hr : r < k)
    (pos : ∀ i, 0 < α i) (unit : total vs α = 1) :
    dot vs (target k r α) (target k r α) ≤ (1:ℝ)^2 := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lt : (r:ℝ)+1 ≤ k := by exact_mod_cast hr
  have lo : 0 ≤ 4 * (k:ℝ) - 2 * (r:ℝ) - 1 := by linarith
  have hi : 4 * (k:ℝ) - 2 * (r:ℝ) - 1 ≤ 4 * k := by linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [one_pow,←unit]
  apply total_mono
  intro i
  have nn : 0 ≤ target k r α i :=
    div_nonneg (mul_nonneg lo (pos i).le) (by positivity)
  have le : target k r α i ≤ α i := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (k:ℝ))).mpr
    exact (mul_le_mul_of_nonneg_right hi (pos i).le).trans_eq (mul_comm _ _)
  have u : α i ≤ 1 :=
    (CutCertificate.term_le_total vs α (fun j => (pos j).le) i (g.allV i)).trans_eq unit
  exact (mul_le_of_le_one_right nn (le.trans u)).trans le

private theorem natR (r : ℕ) : (Rates.natR r : ℝ) = r := by
  induction r with
  | zero => rw [Rates.natR_zero,Nat.cast_zero]
  | succ r ih => rw [Rates.natR_succ,ih,Nat.cast_succ]

omit [DecidableEq V] in
private theorem target_difference (hr : r < k) (α z : V → ℝ) (i : V) :
    Rates.residual k r (α i) (z i) = 4 * (k:ℝ) * (z i - target k r α i) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold target Rates.residual
  rw [natR,natR,mul_sub,mul_div_cancel₀ _ (by positivity : 4 * (k:ℝ) ≠ 0)]

/-- The returned squared occupation vector is positive before taking
    square roots. The same estimate discharges the residual test in Rates. -/
theorem rate (g : Graph vs es src dst) (hr : r < k)
    (hq : 0 < q) (floor : ∀ i, 2*q ≤ α i) (unit : total vs α = 1)
    (limit : ∀ i, q ≤ d i ∧ d i ≤ 1) (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (solver : Approx vs es src dst (fun i => (d i)⁻¹) w (target k r α) y ε)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es 1 q⁻¹ W 1 (q / (2*k))) :
    (∀ i, 0 < y i) ∧ ∀ i,
      -α i ≤ Rates.residual k r (α i) (applyM vs es src dst (fun j => (d j)⁻¹) w y i) ∧
      Rates.residual k r (α i) (applyM vs es src dst (fun j => (d j)⁻¹) w y i) ≤ α i := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have pos : ∀ i, 0 < α i := fun i => lt_of_lt_of_le (by positivity) (floor i)
  have b : Bounds (fun i => (d i)⁻¹) w 1 q⁻¹ W := by
    refine ⟨one_pos,by positivity,wn,?_,hw⟩
    intro i
    have dp := hq.trans_le (limit i).1
    exact ⟨(one_le_inv₀ dp).mpr (limit i).2, inv_anti₀ hq (limit i).1⟩
  have tol : 0 ≤ q / (2*(k:ℝ)) := by positivity
  have err := absolute g b solver (target_size g hr pos unit)
    (precision b es zero_le_one tol lo hi)
  let z := applyM vs es src dst (fun j => (d j)⁻¹) w y
  have eq : 4 * (k:ℝ) * (q / (2*k)) = 2*q := by field_simp; ring
  have bounds (i) : -α i ≤ Rates.residual k r (α i) (z i) ∧
      Rates.residual k r (α i) (z i) ≤ α i := by
    rw [target_difference hr α z]
    have c := Sketch.coordinate vs _ _ tol g.allV err i
    have l := mul_le_mul_of_nonneg_left c.1 (by positivity : 0 ≤ 4 * (k:ℝ))
    have h := mul_le_mul_of_nonneg_left c.2 (by positivity : 0 ≤ 4 * (k:ℝ))
    unfold z
    constructor <;> linarith only [l,h,eq,floor i]
  exact ⟨Rates.raw_positive vs _ _ y α g.allV (b.nn es src dst) b.pos pos k r hr bounds,bounds⟩

omit [DecidableEq V] in
private theorem from_residual {a b : ℝ} (hr : r < k) (ha : 0 < a)
    (err : -a ≤ Rates.residual k r a b ∧ Rates.residual k r a b ≤ a) :
    a / 2 ≤ b ∧ b ≤ a := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lt : (r:ℝ)+1 ≤ k := by exact_mod_cast hr
  have step := mul_le_mul_of_nonneg_right lt ha.le
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) ha.le
  unfold Rates.residual at err
  rw [natR,natR] at err
  constructor <;> apply le_of_mul_le_mul_left _ hk <;> linarith

/-- Coordinate bounds before the square root, including the lower
bound needed for relative accuracy after rounding. -/
theorem rate_box (g : Graph vs es src dst) (hr : r < k)
    (hq : 0 < q) (floor : ∀ i, 2*q ≤ α i) (unit : total vs α = 1)
    {d₀ : V → ℝ} (prev : ∀ i, q ≤ d₀ i ∧ d₀ i ≤ 1)
    (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (solver : Approx vs es src dst (fun i => (d₀ i)⁻¹) w (target k r α) y ε)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es 1 q⁻¹ W 1 (q / (2*k))) :
    (∀ i, q*q ≤ y i) ∧ (∀ i, y i ≤ 1) := by
  have pos : ∀ i, 0 < α i := fun i => lt_of_lt_of_le (by positivity) (floor i)
  have top : ∀ i, α i ≤ 1 := fun i =>
    (CutCertificate.term_le_total vs α (fun j => (pos j).le) i (g.allV i)).trans_eq unit
  have nonneg : ∀ i j, 0 ≤ adj es src dst w i j :=
    (show Bounds (fun _ : V => 1) w 1 1 W from
       ⟨one_pos,one_pos,wn,fun _ => ⟨le_rfl,le_rfl⟩,hw⟩).nn es src dst
  let d := fun i => (d₀ i)⁻¹
  have hp (i) : 0 < d₀ i := hq.trans_le (prev i).1
  have dp : ∀ i, 0 < d i := fun i => inv_pos.mpr (hp i)
  have out := rate g hr hq floor unit prev wn hw solver lo hi
  have bounded := fun i => from_residual hr (pos i) (out.2 i)
  have lower : ∀ i, q*q ≤ y i := by
    refine Rates.solve_mono vs _ d (fun _ => q*q) y g.allV nonneg dp ?_
    intro i
    rw [Rates.lap_const,add_zero]
    refine le_trans ?_ (bounded i).1
    apply le_trans _ (show q ≤ α i / 2 by linarith [floor i])
    exact (inv_mul_le_iff₀ (hp i)).mpr (mul_le_mul_of_nonneg_right (prev i).1 hq.le)
  have higher : ∀ i, y i ≤ 1 := by
    refine Rates.solve_mono vs _ d y (fun _ => 1) g.allV nonneg dp ?_
    intro i
    rw [Rates.lap_const,add_zero,mul_one]
    exact ((bounded i).2.trans (top i)).trans ((one_le_inv₀ (hp i)).mpr (prev i).2)
  exact ⟨lower,higher⟩

/-- A single requested tolerance suffices at all rate iterations. The
    diagonal bounds are proved inductively from the approximate outputs.
    No a priori bound on the computed occupation vectors is assumed. -/
theorem rate_trace_of_bounded (g : Graph vs es src dst)
    (hq : 0 < q) (q1 : q ≤ 1) (floor : ∀ i, 2*q ≤ α i) (unit : total vs α = 1)
    (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (h x : ℕ → V → ℝ) (init : h 0 = fun _ => 1)
    (root : ∀ r, r < k → ∀ i, h (r+1) i = Real.sqrt (x r i))
    (solver : ∀ r, r < k → (∀ i, q ≤ h r i ∧ h r i ≤ 1) →
      Approx vs es src dst (fun i => (h r i)⁻¹) w (target k r α) (x r) ε)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es 1 q⁻¹ W 1 (q / (2*k))) :
    (∀ r, r ≤ k → ∀ i, q ≤ h r i ∧ h r i ≤ 1) ∧
    (∀ r, r < k → ∀ i, 0 < x r i) ∧
    Rates.Trace vs (adj es src dst w) α k h (fun r i => (h r i)⁻¹ * x r i) := by
  have pos : ∀ i, 0 < α i := fun i => lt_of_lt_of_le (by positivity) (floor i)
  have box (r) (hr : r ≤ k) : ∀ i, q ≤ h r i ∧ h r i ≤ 1 := by
    induction r with
    | zero => intro i; rw [init]; exact ⟨q1,le_rfl⟩
    | succ r ih =>
      have prev := ih (by omega)
      obtain ⟨lower,higher⟩ := rate_box g hr hq floor unit prev wn hw (solver r hr prev) lo hi
      intro i
      rw [root r hr i]
      constructor
      · exact (Real.le_sqrt hq.le ((mul_nonneg hq.le hq.le).trans (lower i))).mpr (by rw [sq]; exact lower i)
      · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using higher i⟩
  have out := fun r (hr : r < k) => rate g hr hq floor unit (box r hr.le) wn hw (solver r hr (box r hr.le)) lo hi
  have eq (r) (hr : r < k) : Rates.sqv (h (r+1)) = x r := by
    funext i
    unfold Rates.sqv
    rw [root r hr i,Real.mul_self_sqrt ((out r hr).1 i).le]
  refine ⟨box,fun r hr => (out r hr).1, Rates.of_residual vs _ α k h _ pos init ?_ ?_ ?_⟩
  · intro r hr i
    rw [root r hr i]
    exact Real.sqrt_nonneg _
  · intro r hr i
    rw [eq r hr, mul_comm, ← mul_assoc, mul_inv_cancel₀ (hq.trans_le (box r hr.le i).1).ne',
      one_mul]
  · intro r hr i
    unfold Rates.effective
    rw [eq r hr]
    exact (out r hr).2 i

theorem rate_trace (g : Graph vs es src dst)
    (hq : 0 < q) (q1 : q ≤ 1) (floor : ∀ i, 2*q ≤ α i) (unit : total vs α = 1)
    (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (h x : ℕ → V → ℝ) (init : h 0 = fun _ => 1)
    (root : ∀ r, r < k → ∀ i, h (r+1) i = Real.sqrt (x r i))
    (solver : ∀ r, r < k → Approx vs es src dst (fun i => (h r i)⁻¹) w (target k r α) (x r) ε)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es 1 q⁻¹ W 1 (q / (2*k))) :
    (∀ r, r ≤ k → ∀ i, q ≤ h r i ∧ h r i ≤ 1) ∧
    (∀ r, r < k → ∀ i, 0 < x r i) ∧
    Rates.Trace vs (adj es src dst w) α k h (fun r i => (h r i)⁻¹ * x r i) := by
  exact rate_trace_of_bounded g hq q1 floor unit wn hw h x init root
    (fun r hr _ => solver r hr) lo hi

end UniformCut.SDD
