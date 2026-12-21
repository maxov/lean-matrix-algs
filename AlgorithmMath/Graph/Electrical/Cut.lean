import AlgorithmMath.Graph.Electrical.Basic
import AlgorithmMath.Graph.Cut.Basic
import Mathlib.Tactic.FieldSimp

/-! Electrical cut certificates. Supply is signed, so internal edges cancel
exactly. All formulas allow repeated edges and arbitrary orientations. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms (Vec)
open Matrix Finset
noncomputable section

variable {n m : ℕ} (G : Graph n m) (S : Finset (Fin n))

def outflow (j : Vec m) : ℝ := ∑ i ∈ S, (G.incidenceᵀ *ᵥ j) i

def current : Vec m := G.flux (P G *ᵥ Cut.indicator S)

theorem indicator_dot (x : Vec n) :
    dotProduct (Cut.indicator S) x = ∑ i ∈ S, x i := by
  simp [dotProduct, Cut.indicator, ite_mul]

theorem outflow_eq (j : Vec m) : outflow G S j = ∑ e,
    (Cut.indicator S (G.src e) - Cut.indicator S (G.dst e)) * j e := by
  rw [outflow, ← indicator_dot, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, G.incidence_apply]

/-- Only crossing edges contribute, with a sign determined by their orientation. -/
theorem outflow_le (j : Vec m) :
    |outflow G S j| ≤ ∑ e, if G.src e ∈ S ↔ G.dst e ∈ S then 0 else |j e| := by
  rw [outflow_eq]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro e _
  by_cases h : G.src e ∈ S <;> by_cases k : G.dst e ∈ S <;> simp [Cut.indicator,h,k]

/-- Capacities need not coincide with the jump rates. -/
theorem certificate (j : Vec m) (u : Vec m) (C : ℝ)
    (load : ∀ e, |j e| ≤ C * u e) :
    |outflow G S j| ≤ C * ∑ e, if G.src e ∈ S ↔ G.dst e ∈ S then 0 else u e := by
  refine (outflow_le G S j).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  split <;> simp [load e]

theorem divergence : G.incidenceᵀ *ᵥ current G S = Cut.indicator S - P G *ᵥ Cut.indicator S := by
  rw [current, ← G.lap_apply]
  have h := solve G (Cut.indicator S)
  rw [add_mulVec, one_mulVec, add_comm] at h
  exact eq_sub_of_add_eq h

theorem outflow_energy :
    outflow G S (current G S) =
      dotProduct (Cut.indicator S) ((1 - P G) *ᵥ Cut.indicator S) := by
  rw [outflow, divergence, sub_mulVec, one_mulVec, indicator_dot]

theorem hit (i : Fin n) : (P G *ᵥ Cut.indicator S) i = ∑ j ∈ S, P G i j := by
  change dotProduct (P G i) _ = _
  rw [dotProduct_comm, indicator_dot]

/-- Equation (1). The total probability of stopping outside S, summed
over all starts inside S, equals the net boundary current. -/
theorem escape :
    outflow G S (current G S) = ∑ i ∈ S, ∑ j ∈ Sᶜ, P G i j := by
  rw [outflow, divergence]
  apply sum_congr rfl
  intro i hi
  rw [Pi.sub_apply, hit, show Cut.indicator S i = 1 by simp [Cut.indicator, hi]]
  exact sub_eq_of_eq_add' ((row_sum G i).symm.trans (sum_add_sum_compl S _).symm)

/-- Variational form of the upper spectral bound on the centered subspace. -/
def Fast : Prop :=
  ∀ x : Vec n, (∑ i, x i) = 0 → dotProduct x (P G *ᵥ x) ≤ (3/4:ℝ) * dotProduct x x

def centered : Vec n := Cut.indicator S - ((S.card:ℝ) / n) • (1 : Vec n)

theorem centered_sum (hn : 0 < n) : ∑ i, centered S i = 0 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  simp only [centered, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, sum_sub_distrib, Cut.sum_indicator, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem centered_norm (hn : 0 < n) :
    dotProduct (centered S) (centered S) = (S.card:ℝ) * (n - (S.card:ℝ)) / n := by
  have h : (n:ℝ) ≠ 0 := by positivity
  have self : dotProduct (Cut.indicator S) (Cut.indicator S) = (S.card:ℝ) := by
    rw [indicator_dot]
    simp [Cut.indicator]
  unfold centered
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, self, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, one_dotProduct_one, Fintype.card_fin,
    one_dotProduct, dotProduct_one, Cut.sum_indicator]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem center_energy :
    outflow G S (current G S) = dotProduct (centered S) ((1-P G) *ᵥ centered S) := by
  have h : (1 - P G) *ᵥ (1 : Vec n) = 0 := by
    rw [sub_mulVec, one_mulVec, preserves_constants, sub_self]
  have ht : (1 - P G)ᵀ = (1 - P G) := by rw [transpose_sub, transpose_one, symmetric]
  have v : (1 : Vec n) ᵥ* (1 - P G) = 0 := by rw [← mulVec_transpose, ht, h]
  rw [outflow_energy, centered, mulVec_sub, mulVec_smul, h, smul_zero, sub_zero,
    sub_dotProduct, smul_dotProduct, dotProduct_mulVec (1 : Vec n), v, zero_dotProduct,
    smul_zero, sub_zero]

theorem balance_le (hn : 0 < n) :
    (Cut.balance S : ℝ)/2 ≤ dotProduct (centered S) (centered S) := by
  rw [centered_norm S hn]
  have card : S.card ≤ n := by simpa using S.card_le_univ
  have hn' : (0:ℝ) < n := by positivity
  have le₁ : (Cut.balance S : ℝ) ≤ S.card := by exact_mod_cast min_le_left S.card (n-S.card)
  have le₂ : (Cut.balance S : ℝ) ≤ n - (S.card:ℝ) := by
    rw [← Nat.cast_sub card]
    exact_mod_cast min_le_right S.card (n-S.card)
  rw [le_div_iff₀ hn']
  have hc : (S.card:ℝ) ≤ n := by exact_mod_cast card
  nlinarith [mul_le_mul_of_nonneg_right le₁ (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_right le₂ (Nat.cast_nonneg S.card)]

/-- The fast-walk lower bound holds simultaneously for all colorings. -/
theorem fast_outflow (fast : Fast G) (hn : 0 < n) :
    (Cut.balance S : ℝ)/8 ≤ outflow G S (current G S) := by
  rw [center_energy, sub_mulVec, one_mulVec, dotProduct_sub]
  linarith [fast _ (centered_sum S hn), balance_le S hn]

end
end GraphAlgorithms.Electrical
