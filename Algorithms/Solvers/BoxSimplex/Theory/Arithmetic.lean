module

public import Algorithms.Solvers.BoxSimplex.Theory.Convergence
public import Foundations.Optimization.Weights

/-! Evaluating exponential factors by repeated squaring. Given an a priori
bound `2^L` on the magnitude of the simplex bias, the number of squarings
is linear in L and logarithmic in the iteration count. All solver updates
then use arithmetic and comparisons only. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Real

def squarings (L n : ℕ) := 2*L + n.log2 + 2

def factor (m : ℕ) (r : ℝ) := (fun x : ℝ => x*x)^[m] (1 + r / 2^m)

private theorem squares (m : ℕ) (x : ℝ) :
    (fun y : ℝ => y*y)^[m] x = x^(2^m : ℕ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul,sq]

theorem factor_spec {L n : ℕ} (hn : 0 < n) {r : ℝ} (hr : |r| ≤ 2^L) :
    let x := factor (squarings L n) r
    0 < x ∧ |log x - r| ≤ 1/n := by
  let m := squarings L n
  let B : ℝ := 2^L
  let N : ℝ := 2^m
  have bp : 0 < B := by unfold B; positivity
  have np : 0 < N := by unfold N; positivity
  have npos : 0 < (n:ℝ) := by positivity
  have b1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have big : 2*B^2*n ≤ N := by
    have p : (n:ℝ) ≤ 2^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := n)).le
    have eq : N = 2*B^2*2^(n.log2+1) := by
      unfold N B m squarings
      rw [pow_add,pow_add,mul_comm 2 L,pow_mul,pow_succ]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left p (by positivity)
  have up : B/N ≤ 1/2 := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ np (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg B)]
  have amp : |r/B| ≤ 1 := by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp,one_mul]; exact hr
  obtain ⟨pos,lo⟩ := Weights.log_growth (div_pos bp np) up amp
  rw [show B/N * (r/B) = r/N by field_simp] at pos lo
  have hi := log_le_sub_one_of_pos pos
  have bd : N * (2*(B/N)^2) ≤ 1/n := by
    field_simp
    linarith
  intro x
  have eq : x = (1+r/N)^(2^m : ℕ) := squares _ _
  rw [eq,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨pow_pos pos _,abs_le.mpr ?_⟩
  change -(1/(n:ℝ)) ≤ N*log (1+r/N) - r ∧ N*log (1+r/N) - r ≤ 1/(n:ℝ)
  have e : N*(r/N) = r := by field_simp
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo np.le,
    mul_le_mul_of_nonneg_left hi np.le,show (0:ℝ) ≤ 1/n by positivity]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {A : X → Y → ℝ} {b : Y → ℝ} (c : X → ℝ)

theorem arithmetic_spec (norm : Columns A) {L n : ℕ} (hn : 0 < n)
    (bounded : ∀ j, |b j| ≤ 2^L) :
    Saddle A b c (solve A b c (factor (squarings L n)) n)
      (225 * ((Fintype.card Y).log2 + 1 : ℝ) / n) := by
  have pr : Precision b (factor (squarings L n)) (1/n) := by
    intro j r h
    apply factor_spec hn
    linarith [bounded j,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)]
  obtain ⟨ok,bd⟩ := solve_spec c norm pr hn
  refine ⟨ok,fun u hu => (bd u hu).trans (add_le_add le_rfl ?_)⟩
  let d := Fintype.card Y
  have lg : log d ≤ (d.log2:ℝ)+1 := by
    have p : (d:ℝ) ≤ 2^(d.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := d)).le
    have h := log_le_log (by unfold d; positivity) p
    rw [log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]))
  change (1 + 64*log d)/n + 160*(1/(n:ℝ)) ≤ 225*((d.log2:ℝ)+1)/n
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d.log2]) (by positivity)

end RAMLib.BoxSimplex
