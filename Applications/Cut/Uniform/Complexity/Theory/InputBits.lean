/-
  Bound the integer grid codes on the good event, and control growth of
  recentered approximate power iterates under a relative energy guarantee.
-/
import Applications.Cut.Uniform.Rounding.Theory.Precision
import Applications.Cut.Uniform.Trials.Theory.Snapped
import Applications.Cut.Uniform.Complexity.Theory.TailBudget
noncomputable section
namespace UniformCut.Work
open Sides CutCertificate Observed MeasureTheory Spectral

variable {V E : Type} {vs : List V} {es : List E} {src dst : E → V}

theorem mesh_floor [DecidableEq V] {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}
    (n : 2 ≤ vs.length) (cert : Clipping.Certificate vs es src dst u t F)
    {r : ℕ} (b : bits vs.length ≤ r) :
    ((2:ℝ)^(49*r))⁻¹ ≤ Grid.mesh vs (Tape.accuracy vs es (tolerance r)) := by
  have mp := zero_lt_one.trans_le (Clipping.edges cert)
  obtain ⟨_,h,lo,hi,_⟩ := Conditioning.bit_bounds (b:=0) n mp cert.density b
    (B:=0) le_rfl (by positivity)
  have v : Conditioning.absolute r ≤ Tape.accuracy vs es (tolerance r) :=
    le_min (by unfold tolerance; linarith) (by linarith)
  have a : (vs.length:ℝ) + 1 ≤ 2^r := by
    exact_mod_cast (Nat.succ_le_of_lt (width vs.length)).trans (Nat.pow_le_pow_right (by decide) b)
  unfold Grid.mesh
  have eq : ((2:ℝ)^(49*r))⁻¹ = Conditioning.absolute r / 2^r := by
    rw [show 49*r = r*48+r by omega, pow_add, Conditioning.absolute,div_eq_mul_inv,mul_inv]
  rw [eq]
  exact div_le_div₀ (h.le.trans v) v (by positivity) a

theorem rounded_code {x δ : ℝ} {r : ℕ} (b : ((2:ℝ)^(49*r))⁻¹ ≤ δ) (h : |x| ≤ cap r) :
    |(⌊x/δ⌋:ℝ)| ≤ (2:ℝ)^(54*r+1) := by
  have pos : 0 < δ := lt_of_lt_of_le (by positivity) b
  have q : |x/δ| ≤ (2:ℝ)^(54*r) := by
    rw [abs_div,abs_of_pos pos]
    refine le_trans (div_le_div₀ (abs_nonneg x |>.trans h) h (by positivity) b) ?_
    rw [cap,div_inv_eq_mul,←pow_add,show 5*r+49*r=54*r by omega]
  have a := (abs_le.mp q).1
  have c := (abs_le.mp q).2
  have d := Int.floor_le (x/δ)
  have e := Int.lt_floor_add_one (x/δ)
  have one := one_le_pow₀ (n:=54*r) (show (1:ℝ) ≤ 2 by norm_num)
  rw [pow_succ,abs_le]
  constructor <;> linarith

/-- Every relevant coordinate of a rounded draw has a small integer code. -/
theorem codes [DecidableEq V] {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}
    (n : 2 ≤ vs.length) (cert : Clipping.Certificate vs es src dst u t F)
    {r L : ℕ} (b : bits vs.length ≤ r) (z : ℕ → Draw V) (ok : ¬ Huge V L r z)
    (k : ℕ) (hk : k < L) :
    let code := Grid.encode vs (72*r) (Tape.accuracy vs es (tolerance r)) (z k)
    (∀ i, |(code.1 i:ℝ)| ≤ 2^(54*r+1)) ∧
    (∀ j i, |(code.2 j i:ℝ)| ≤ 2^(54*r+1)) := by
  have floor := mesh_floor n cert b
  have safe : ¬ Oversized (batch V r) (cap r) (z k) := fun h => ok ⟨k,hk,h⟩
  refine ⟨fun i => rounded_code floor (x:=(z k).1 i) (le_of_not_gt ?_),?_⟩
  · exact fun large => safe ⟨i,Or.inl large⟩
  · intro j i
    exact rounded_code floor (x:=(z k).2 j i) (le_of_not_gt
      (fun large => safe ⟨i,Or.inr ⟨j.val,List.mem_range.mpr j.isLt,large⟩⟩))

/-- A squared norm bound for the sum of two vectors. -/
theorem sum_square {z x y : V → ℝ} (e : ∀ i, z i = x i + y i) :
    dot vs z z ≤ 2 * (dot vs x x + dot vs y y) := by
  unfold dot
  rw [←total_add, ←total_scale]
  apply total_mono
  intro i
  rw [e]
  nlinarith [sq_nonneg (x i - y i)]

theorem centered_le (vs : List V) (z y : V → ℝ) (a : ℝ)
    (center : total vs z = 0) (eq : ∀ i, y i = z i + a) :
    dot vs z z ≤ dot vs y y := by
  have h := Ground.centered_norm vs z (-a) center
  simp only [sub_neg_eq_add,←eq] at h
  exact h

variable [DecidableEq V]

theorem approx_growth {w : E → ℝ} {z y : V → ℝ} {W ε : ℝ} (G : Graph vs es src dst)
    (box : SDD.Bounds (fun _ : V => 1) w 1 1 W)
    (approx : SDD.Approx vs es src dst (fun _ => 1) w z y ε) (he : ε^2 ≤ 1) :
    dot vs y y ≤ 4 * dot vs z z := by
  obtain ⟨x,hx,bound⟩ := approx
  have eig := (SDD.spectral G box x).1
  simp only [hx,one_mul] at eig
  let e := fun i => y i - x i
  have a := (SDD.energy_bounds G box x).1
  have b := (SDD.energy_bounds G box e).1
  rw [one_mul] at a b
  have small := mul_le_mul_of_nonneg_right he ((square_nonneg vs x).trans a)
  have h := sum_square (vs:=vs) (x:=x) (y:=e) (z:=y) (fun i => by unfold e; ring)
  change SDD.energy vs es src dst (fun _ => 1) w e e ≤ _ at bound
  linarith only [a,b,bound,eig,small,h]

/-- The solve error needed for a power iteration can be fixed before it
    starts. Even a factor-two increase in norm at every step is affordable. -/
theorem power_size {w : E → ℝ} {W ε : ℝ} (G : Graph vs es src dst)
    (box : SDD.Bounds (fun _ : V => 1) w 1 1 W)
    (r : ℕ) (g y : ℕ → V → ℝ) (shift : ℕ → ℝ)
    (start : dot vs (g 0) (g 0) ≤ ((2:ℝ)^(7*r))^2)
    (center : ∀ i, i < 6*r → total vs (g (i+1)) = 0)
    (shifted : ∀ i, i < 6*r → ∀ j, y i j = g (i+1) j + shift i)
    (solve : ∀ i, i < 6*r → SDD.Approx vs es src dst (fun _ => 1) w (g i) (y i) ε)
    (he : ε^2 ≤ 1) (i : ℕ) (hi : i ≤ 6*r) :
    dot vs (g i) (g i) ≤ ((2:ℝ)^(r*13))^2 := by
  have aux (j : ℕ) (hj : j ≤ 6*r) : dot vs (g j) (g j) ≤ ((2:ℝ)^(7*r+j))^2 := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have lt : j < 6*r := hj
      have h := (centered_le vs (g (j+1)) (y j) (shift j) (center j lt) (shifted j lt)).trans
        (approx_growth G box (solve j lt) he)
      refine h.trans ((mul_le_mul_of_nonneg_left (ih lt.le) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
      rw [← Nat.add_assoc, pow_succ (2:ℝ) (7*r+j)]
      ring
  exact (aux i hi).trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)) _)

end UniformCut.Work
