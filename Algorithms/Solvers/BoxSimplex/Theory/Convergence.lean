module

public import Algorithms.Solvers.BoxSimplex.Theory.Step

/-! The accelerated solver maintains the average of the predictors online.
With exact exponentials, `⌈(1 + 64 log d) / ε⌉` iterations suffice for gap
`ε` on the d-dimensional simplex. Approximate exponentials cost a single
additive term in the final gap. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy Finset Real

variable {X Y I : Type} [Fintype X] [Fintype Y]

def uniform (_ : Y) : ℝ := (Fintype.card Y : ℝ)⁻¹

def initial : Point X Y := ⟨0,uniform⟩

theorem start [Nonempty Y] : Interior (uniform (Y := Y)) := by
  have h : 0 < (Fintype.card Y : ℝ) := by positivity
  refine ⟨fun _ => inv_pos.mpr h,?_⟩
  simp [uniform,h.ne']

private theorem kl_uniform [Nonempty Y] {p : Y → ℝ} (hp : Simplex p) :
    kl uniform p ≤ log (Fintype.card Y) := by
  have h : ∑ i, p i * log (p i) ≤ 0 := by
    apply sum_nonpos
    intro i _
    have hi : p i ≤ 1 := by
      rw [← hp.2]
      exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)
    exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (log_nonpos (hp.1 i) hi)
  unfold kl rel
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib,hp.2,
    (start (Y := Y)).2]
  unfold uniform
  rw [← sum_mul,hp.2,log_inv]
  linarith

variable (A : X → Y → ℝ)

theorem potential_initial [Nonempty Y] (norm : Columns A) {u : Point X Y}
    (hu : Feasible u) : potential A ⟨initial,uniform⟩ u ≤ 1 + 64*log (Fintype.card Y) := by
  have bd : ∑ j, ∑ i, |A i j| * (u.y j * u.x i^2) ≤ 1 := by
    rw [← hu.2.2]
    apply sum_le_sum
    intro j _
    calc
      _ ≤ ∑ i, |A i j| * u.y j := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hu.2.1 _) (by
            nlinarith [sq_abs (u.x i),hu.1 i,abs_nonneg (u.x i)])) (abs_nonneg _)
      _ ≤ u.y j := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (hu.2.1 _) (norm j)
  simp only [potential,divergence,initial,mixed,Pi.zero_apply,sub_zero,mul_zero,zero_mul,add_zero]
  linarith [kl_uniform hu.2]

def mix (n : ℕ) (x y : I → ℝ) := ((n:ℝ)+1)⁻¹ • ((n:ℝ) • x + y)

def average (n : ℕ) (z p : Point X Y) : Point X Y := ⟨mix n z.x p.x,mix n z.y p.y⟩

omit [Fintype X] in
theorem feasible_average (n : ℕ) {z p : Point X Y} (hz : Feasible z) (hp : Feasible p) :
    Feasible (average n z p) := by
  have pos : 0 < (n:ℝ)+1 := by positivity
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · simp only [average,mix,Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos pos]
    rw [inv_mul_le_iff₀ pos,mul_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) (hz.1 _)) (hp.1 _)
  · exact mul_nonneg (inv_nonneg.mpr pos.le)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz.2.1 _)) (hp.2.1 _))
  simp only [average,mix,Pi.smul_apply,Pi.add_apply,smul_eq_mul,← mul_sum,sum_add_distrib,
    hz.2.2,hp.2.2,mul_one,inv_mul_cancel₀ pos.ne']

variable (b : Y → ℝ) (c : X → ℝ) (E : ℝ → ℝ)

private theorem regret_average (n : ℕ) (z p u : Point X Y) :
    let q := average n z p
    ((n:ℝ)+1)*(payoff A b c q.x u.y - payoff A b c u.x q.y) =
      n*(payoff A b c z.x u.y - payoff A b c u.x z.y) +
      (payoff A b c p.x u.y - payoff A b c u.x p.y) := by
  intro q
  have eq (r : Point X Y) : payoff A b c r.x u.y - payoff A b c u.x r.y =
      -cost (gradient A b c u) u r := by rw [gap]; ring
  rw [eq,eq,eq]
  simp only [q,average,mix,cost,dotProduct_sub,dotProduct_smul,dotProduct_add,smul_eq_mul]
  have pos : 0 < (n:ℝ)+1 := by positivity
  field_simp
  ring

/-- The solver state and the running average. -/
def run : ℕ → State X Y × Point X Y
  | 0 => (⟨initial,uniform⟩,initial)
  | n+1 =>
      let (s,q) := run n
      (step A b c E s,average n q (predictAt A b c E s))

def solve (n : ℕ) := (run A b c E n).2

variable {A b E} {δ : ℝ} [Nonempty Y]

private theorem invariant (norm : Columns A) (pr : Precision b E δ) (n : ℕ) :
    let (s,q) := run A b c E n
    s.Valid ∧ Feasible q ∧ ∀ u, Feasible u →
      n * (payoff A b c q.x u.y - payoff A b c u.x q.y) + potential A s u ≤
        1 + 64*log (Fintype.card Y) + n*(160*δ) := by
  induction n with
  | zero =>
    have h : Valid (initial (X := X) (Y := Y)) := ⟨fun _ => by simp [initial],start⟩
    refine ⟨⟨h,start⟩,h.feasible,fun u hu => ?_⟩
    simpa only [Nat.cast_zero,zero_mul,zero_add,add_zero] using potential_initial A norm hu
  | succ n ih =>
    rw [run]
    generalize run A b c E n = pair at ih ⊢
    obtain ⟨s,q⟩ := pair
    obtain ⟨hs,hq,ih⟩ := ih
    obtain ⟨hp,hw,bd⟩ := step_spec norm pr c hs
    refine ⟨hw,feasible_average n hq hp.feasible,fun u hu => ?_⟩
    rw [Nat.cast_succ,regret_average]
    linarith [ih u hu,bd u hu]

theorem solve_spec (norm : Columns A) (pr : Precision b E δ)
    {n : ℕ} (hn : 0 < n) :
    Saddle A b c (solve A b c E n) ((1 + 64*log (Fintype.card Y))/n + 160*δ) := by
  obtain ⟨hs,hq,bd⟩ := invariant c norm pr n
  refine ⟨hq,fun u hu => ?_⟩
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have d := bd u hu
  have r := potential_nonneg norm hs hu
  unfold solve
  rw [← sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ h]
  linarith

theorem exact_spec (norm : Columns A) {n : ℕ} (hn : 0 < n) :
    Saddle A b c (solve A b c Real.exp n) ((1 + 64*log (Fintype.card Y))/n) := by
  have h : Precision b Real.exp 0 := fun _ r _ =>
    ⟨exp_pos r,by rw [log_exp,sub_self,abs_zero]⟩
  simpa only [mul_zero,add_zero] using solve_spec c norm h hn

end RAMLib.BoxSimplex
