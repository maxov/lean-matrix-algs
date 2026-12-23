import Algorithms.Solvers.SDP.Theory.Pencil
import Mathlib.Analysis.Matrix.Order

/-!
# Lower bounds for box-constrained semidefinite programs

Any positive semidefinite multiplier bounds the objective from below.
Its stationarity residual is charged exactly by minimizing a linear
function on the box. A sufficiently large penalty converts a gap bound
to either controlled feasibility error or a bounded infeasibility proof.
-/
noncomputable section
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
open scoped MatrixOrder
variable {n d : ℕ} {R : ℝ}

theorem trace_pair_nonneg {A B : Block n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨Y,hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hy,star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same Y).trace_nonneg

def InBox (R : ℝ) (x : Fin d → ℝ) := ∀ i, |x i| ≤ R

def radius (R : ℝ) (c : Fin d → ℝ) := R * ∑ i, |c i|

theorem InBox.bound {x : Fin d → ℝ} (hx : InBox R x) (c : Fin d → ℝ) :
    |c ⬝ᵥ x| ≤ radius R c := by
  unfold radius dotProduct
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _))

theorem box_minimum (hR : 0 ≤ R) (c : Fin d → ℝ) :
    ∃ x, InBox R x ∧ c ⬝ᵥ x = -radius R c := by
  refine ⟨fun i => if c i < 0 then R else -R,fun i => ?_,?_⟩
  · dsimp only
    split <;> simp [abs_of_nonneg hR]
  · unfold dotProduct radius
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : c i < 0
    · simp only [ite_eq_left hi,abs_of_neg hi]
      ring
    · simp only [ite_eq_right hi,abs_of_nonneg (le_of_not_gt hi)]
      ring

namespace Pencil

variable (P : Pencil d n) (c : Fin d → ℝ)

def residual (Y : Block n ℝ) (i : Fin d) :=
  c i - (Y * (P.coeff i).map (Rat.castHom ℝ)).trace

def lower (R : ℝ) (Y : Block n ℝ) :=
  -(Y * P.base.map (Rat.castHom ℝ)).trace - radius R (P.residual c Y)

def payoff (x : Fin d → ℝ) (Y : Block n ℝ) :=
  c ⬝ᵥ x - (Y * P.value x).trace

theorem payoff_eq (x : Fin d → ℝ) (Y : Block n ℝ) :
    P.payoff c x Y =
      -(Y * P.base.map (Rat.castHom ℝ)).trace + P.residual c Y ⬝ᵥ x := by
  rw [payoff,value,Matrix.mul_add,Matrix.mul_sum,trace_add,trace_sum]
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul,dotProduct,residual,sub_mul,
    Finset.sum_sub_distrib]
  simp_rw [mul_comm (x _)]
  ring

theorem lower_le {x : Fin d → ℝ} (hx : InBox R x) (Y : Block n ℝ) :
    P.lower c R Y ≤ P.payoff c x Y := by
  rw [lower,payoff_eq,sub_eq_add_neg]
  exact add_le_add_right (abs_le.mp (hx.bound _)).1 _

theorem lower_eq (hR : 0 ≤ R) (Y : Block n ℝ) :
    ∃ x, InBox R x ∧ P.payoff c x Y = P.lower c R Y := by
  obtain ⟨x,hx,h⟩ := box_minimum hR (P.residual c Y)
  exact ⟨x,hx,by rw [payoff_eq,lower,h,sub_eq_add_neg]⟩

theorem dual_bound {Y : Block n ℝ} (hy : Y.PosSemidef) {x : Fin d → ℝ}
    (hx : InBox R x) (hf : P.Feasible x) : P.lower c R Y ≤ c ⬝ᵥ x :=
  (P.lower_le c hx Y).trans (sub_le_self _ (trace_pair_nonneg hy hf))

theorem infeasible {Y : Block n ℝ} (hy : Y.PosSemidef)
    (cert : radius R c < P.lower c R Y) :
    ∀ x, InBox R x → ¬ P.Feasible x := by
  intro x hx hf
  exact cert.not_ge ((P.dual_bound c hy hx hf).trans (abs_le.mp (hx.bound c)).2)

/-- A relaxed point and a multiplier accompanied by a certified penalty gap.
The penalty is the trace budget in the bounded minimax formulation. -/
structure Certificate (R S ε : ℝ) (x : Fin d → ℝ) (t : ℝ) (Y : Block n ℝ) : Prop where
  box : InBox R x
  slack : 0 ≤ t
  primal : (P.value x + t • (1 : Block n ℝ)).PosSemidef
  dual : Y.PosSemidef
  cap : Y.trace ≤ S
  gap : c ⬝ᵥ x + S*t ≤ P.lower c R Y + ε

namespace Certificate
variable {P c} {S ε t : ℝ} {x : Fin d → ℝ} {Y : Block n ℝ}
    (h : P.Certificate c R S ε x t Y)
include h

theorem objective (z : Fin d → ℝ) (hz : InBox R z) (feas : P.Feasible z) :
    c ⬝ᵥ x ≤ c ⬝ᵥ z + ε :=
  (le_add_of_nonneg_right (mul_nonneg (h.dual.trace_nonneg.trans h.cap) h.slack)).trans
    (h.gap.trans (add_le_add_left (P.dual_bound c h.dual hz feas) _))

theorem alternative {δ : ℝ} (budget : 2 * radius R c + ε ≤ S * δ) (pos : 0 < S) :
    t ≤ δ ∨ radius R c < P.lower c R Y := by
  refine or_iff_not_imp_left.mpr fun ht => ?_
  have a := (abs_le.mp (h.box.bound c)).1
  have b := mul_lt_mul_of_pos_left (lt_of_not_ge ht) pos
  linarith only [a,b,h.gap,budget]

end Certificate
end Pencil
end MatrixAlgorithms.SDP
