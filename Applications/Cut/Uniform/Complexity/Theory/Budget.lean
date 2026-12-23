import Applications.Cut.Uniform.Complexity.Theory.ScheduleCost
import Applications.Cut.Uniform.Experiment.Theory.Draws
noncomputable section
namespace UniformCut.Work
open RealCut Observed MeasureTheory

def share (r : ℕ) : ℝ := ((2:ℝ)^r)⁻¹
def tolerance (r : ℕ) : ℝ := ((2:ℝ)^(7*r+3))⁻¹
def batch (V : Type) (r : ℕ) := probes V (72*r) (6*r) (tolerance r)
def radius (n r : ℕ) := Real.sqrt ((n:ℝ) / share r)

theorem share_pos (r) : 0 < share r := by unfold share; positivity
theorem tol_pos (r) : 0 < tolerance r := by unfold tolerance; positivity

theorem power_budget {n r : ℕ} (b : bits n ≤ r) :
    2 * Real.sqrt ((n:ℝ)/share r) ≤ (3/2:ℝ)^(6*r) * share r := by
  have nr : (n:ℝ) ≤ (2:ℝ)^r := by
    exact_mod_cast (width n).le.trans (Nat.pow_le_pow_right (by decide) b)
  have one : 2 ≤ (2:ℝ)^r := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) ((bits_pos n).trans_le b))
  have root : Real.sqrt ((n:ℝ)/share r) ≤ (2:ℝ)^r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [share,div_inv_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right nr (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left root (by norm_num)) ?_
  rw [share, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2:ℝ)^r * 2^r) * 2^r := by gcongr
    _ = (2^3:ℝ)^r := by rw [← pow_mul,Nat.mul_comm,pow_mul]; ring
    _ ≤ _ := by rw [pow_mul]; gcongr; norm_num

theorem accuracy_budget (r : ℕ) :
    tolerance r ≤ (3:ℝ)^(6*r) * share r / (8 * 4^(6*r)) := by
  have aux : (4:ℝ)^(6*r) ≤ (3:ℝ)^(6*r) * 2^(6*r) := by
    rw [← mul_pow]; gcongr; norm_num
  rw [tolerance, share, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
    show 7*r+3 = 6*r+3+r by omega, pow_add _ (6*r+3), pow_add _ (6*r)]
  calc
    _ ≤ 8 * ((3:ℝ)^(6*r) * 2^(6*r)) := mul_le_mul_of_nonneg_left aux (by norm_num)
    _ = _ := by field_simp; ring

theorem probe_budget {m n r : ℕ} (hm : 0 < m) (den : m ≤ n^2) (b : bits n ≤ r) :
    18 * Real.log (2 * (m:ℝ) / share r) ≤ ((72*r:ℕ):ℝ) := by
  have rp := (bits_pos n).trans_le b
  have m2 : (m:ℝ) ≤ ((2:ℝ)^r)^2 := by
    exact_mod_cast den.trans (Nat.pow_le_pow_left
      ((width n).le.trans (Nat.pow_le_pow_right (by decide) b)) 2)
  have top : 2 * (m:ℝ) / share r ≤ 2^(4*r) := by
    rw [share, div_inv_eq_mul]
    calc
      _ ≤ 2 * ((2:ℝ)^r)^2 * 2^r := by gcongr
      _ = (2:ℝ)^(1+r*2+r) := by rw [pow_add, pow_add, pow_mul,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have l := log2_bound (by unfold share; positivity) top
  push_cast at l ⊢
  linarith

theorem tuned {V : Type} {n m L d c : ℕ} (hn : 0 < n) (hm : 0 < m)
    (den : m ≤ n^2) (budget : L ≤ 5 * (bits n^d)^3) :
    let r := precision n d c
    let p := batch V r
    let B := radius n r
    0 < B ∧ 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * share r ∧
      (L:ℝ) * failureBudget n m p (share r) B ≤ ((n:ℝ)^c)⁻¹ := by
  let r := precision n d c
  have b : bits n ≤ r := precision_ge _ _ _
  obtain ⟨pos,sep,fail⟩ := Observed.parameters n m L (batch V r) (share r) hn (share_pos _)
    (power_budget b) (accuracy_budget r)
    (by simpa only [batch,probes,List.length_range] using probe_budget hm den b)
  refine ⟨pos,sep,fail.trans ?_⟩
  have h : 3 * (L:ℝ) * (n:ℝ)^c ≤ (2:ℝ)^r := by exact_mod_cast risk_room (c:=c) budget
  change (L:ℝ)*(3*((2:ℝ)^r)⁻¹) ≤ ((n:ℝ)^c)⁻¹
  field_simp
  linarith

end UniformCut.Work
