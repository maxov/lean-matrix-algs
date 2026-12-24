import Algorithms.Solvers.SDP.Theory.Game

/-! A quantitative interior point converts a penalized certificate to an
exact feasible point. The same multiplier bounds its optimality gap. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d n : ℕ}

def repair (x z : Fin d → ℚ) (σ t : ℚ) : Fin d → ℚ :=
  (σ / (σ+t)) • x + (t / (σ+t)) • z

theorem embed_repair (x z : Fin d → ℚ) (σ t : ℚ) :
    embed (repair x z σ t) =
      ((σ:ℝ) / (σ+t)) • embed x + ((t:ℝ) / (σ+t)) • embed z := by
  ext
  simp [repair,embed]

namespace Pencil
variable {P : Pencil d n} {x z : Fin d → ℝ} {R S t σ ε : ℝ}
  {Y : Block n ℝ} {c : Fin d → ℝ}

theorem value_mix (P : Pencil d n) (x z : Fin d → ℝ) {a b : ℝ} (sum : a+b=1) :
    P.value (a • x + b • z) = a • P.value x + b • P.value z := by
  simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,←Finset.smul_sum,smul_add]
  rw [add_add_add_comm (a • _) _ (b • _),←add_smul,sum,one_smul]

theorem Certificate.repaired (h : P.Certificate c R S ε x t Y)
    (hz : InBox R z) (hs : 0 < σ) (strict : (P.value z - σ • (1 : Block n ℝ)).PosSemidef)
    (penalty : 2 * radius R c ≤ S * σ) :
    let y := (σ / (σ+t)) • x + (t / (σ+t)) • z
    InBox R y ∧ P.Feasible y ∧ c ⬝ᵥ y ≤ P.lower c R Y + ε := by
  have ht := h.slack
  have pos := add_pos_of_pos_of_nonneg hs ht
  have sum : σ / (σ+t) + t / (σ+t) = 1 := by rw [← add_div, div_self pos.ne']
  have a := div_nonneg hs.le pos.le
  have b := div_nonneg ht pos.le
  refine ⟨box_convex d R h.box hz a b sum, ?_, le_trans ?_ h.gap⟩
  · rw [Feasible,value_mix _ _ _ sum]
    have ps := (h.primal.smul a).add (strict.smul b)
    rw [smul_add,smul_sub,smul_smul,smul_smul,
      show σ / (σ+t) * t = t / (σ+t) * σ by ring,
      sub_eq_add_neg,add_add_add_comm,_root_.add_neg_cancel,add_zero] at ps
    exact ps
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    have dist : c ⬝ᵥ z - c ⬝ᵥ x ≤ S * σ := by
      linarith only [(abs_le.mp (hz.bound c)).2,(abs_le.mp (h.box.bound c)).1,penalty]
    have sp := h.dual.trace_nonneg.trans h.cap
    field_simp
    linarith only [mul_le_mul_of_nonneg_right dist ht,mul_nonneg sp (sq_nonneg t)]

theorem Certificate.exact (x z : Fin d → ℚ) (σ t : ℚ)
    (h : P.Certificate c R S ε (embed x) t Y)
    (hz : InBox R (embed z)) (hs : 0 < σ)
    (strict : (P.value (embed z) - (σ:ℝ) • (1 : Block n ℝ)).PosSemidef)
    (penalty : 2 * radius R c ≤ S * σ) :
    let y := embed (repair x z σ t)
    InBox R y ∧ P.Feasible y ∧ c ⬝ᵥ y ≤ P.lower c R Y + ε := by
  rw [embed_repair]
  exact h.repaired hz (Rat.cast_pos.mpr hs) strict penalty

end Pencil
end MatrixAlgorithms.SDP
