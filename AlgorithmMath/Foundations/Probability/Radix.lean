module
public import AlgorithmMath.Foundations.Probability.Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Refinement by a fixed alphabet. The machine can retain the two endpoints
as field values. The growing integer index is a proof device. -/
@[expose] public section
namespace RAMLib.Random
open Finset Filter Topology
noncomputable section

variable {D R : ℕ} {β : Type} [Fintype β]

def extend (j : Fin D) (a : Fin R) := finProdFinEquiv (j,a)

theorem extend_point (j : Fin D) (a : Fin R) :
    point (extend j a) = point j + point a * (edge j - point j) := by
  have hd : 0 < D := Nat.zero_lt_of_lt j.isLt
  have hr : 0 < R := Nat.zero_lt_of_lt a.isLt
  unfold point edge extend
  rw [finProdFinEquiv_apply_val]
  push_cast
  field_simp
  ring

theorem extend_edge (j : Fin D) (a : Fin R) :
    edge (extend j a) = point j + edge a * (edge j - point j) := by
  have hd : 0 < D := Nat.zero_lt_of_lt j.isLt
  have hr : 0 < R := Nat.zero_lt_of_lt a.isLt
  unfold point edge extend
  rw [finProdFinEquiv_apply_val]
  push_cast
  field_simp
  ring

theorem extend_mean (f : Fin (D*R) → ℝ) :
    mean (fun j : Fin D => mean fun a : Fin R => f (extend j a)) = mean f :=
  (mean_prod (fun x : Fin D × Fin R => f (extend x.1 x.2))).symm.trans
    (mean_equiv finProdFinEquiv fun _ => rfl)

namespace Partition
variable (P : Partition β)

theorem extend_cert {j : Fin D} {i : β} (h : P.certify j = some i) (a : Fin R) :
    P.certify (extend j a) = some i := by
  obtain ⟨lo,hi⟩ := (P.certified j i).mp h
  apply (P.certified _ _).mpr
  have nn := sub_nonneg.mpr (point_lt j).le
  rw [Bin.Inside,extend_point,extend_edge]
  exact ⟨lo.trans (le_add_of_nonneg_right (mul_nonneg (unit a).1 nn)),
    le_trans (add_le_add le_rfl (mul_le_of_le_one_left nn (edge_le a)))
      (by linarith)⟩

def payoff (f : β → ℝ) := ∑ i, (P.bin i).width * f i

theorem payoff_nonneg {f : β → ℝ} (nn : ∀ i, 0 ≤ f i) : 0 ≤ P.payoff f :=
  sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (P.bin i).valid) (nn i)

@[simp] theorem payoff_const (c : ℝ) : P.payoff (fun _ => c) = c := by
  rw [payoff,← sum_mul,P.total,one_mul]

theorem unresolved (pos : 0 < D) :
    mean (fun j : Fin D => if (P.certify j).isNone then (1:ℝ) else 0) ≤
      Fintype.card β * (2/(D:ℝ)) := by
  classical
  let : NeZero D := ⟨pos.ne'⟩
  have total := mass_sum (P.certify (R := D))
  rw [Fintype.sum_option] at total
  have loss := sum_le_sum (s := univ) fun i _ => (P.exact_bounds pos i).2
  rw [P.total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at loss
  refine le_trans (b := mass (P.certify (R := D)) none) ?_ (by linarith)
  apply mean_mono
  intro j
  cases P.certify j <;> simp

/-- Resolve a test at a prefix, retaining its continuation on undecided cells. -/
def value (f : β → ℝ) (g : Fin D → ℝ) (j : Fin D) : ℝ :=
  match P.certify j with
  | some i => f i
  | none => g j

theorem stopped (pos : 0 < D) (f : β → ℝ) (nn : ∀ i, 0 ≤ f i)
    (g : Fin D → ℝ) (stop : ∀ j, P.certify j = none → g j ≤ 0) :
    mean (P.value f g) ≤ P.payoff f := by
  classical
  let pay := fun i : Option β => i.elim 0 f
  refine le_trans (b := mean (fun j : Fin D => pay (P.certify j))) (mean_mono ?_) ?_
  · intro j
    unfold value
    cases h : P.certify j
    · exact stop j h
    exact le_rfl
  rw [mean_map,Fintype.sum_option]
  simp only [pay,Option.elim_none,Option.elim_some,mul_zero,zero_add]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.exact_bounds pos i).1 (nn i)

variable [DecidableEq β]

theorem digits_exact (hr : 1 < R) (i : β) :
    Tendsto (fun t : ℕ => mass (P.certify (R := R^t)) (some i)) atTop
      (𝓝 (P.bin i).width) := by
  have vanish := (tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast hr : (1:ℝ) < R)).const_div_atTop 2
  have small : Tendsto (fun t : ℕ => (P.bin i).width - 2/(R:ℝ)^t) atTop
      (𝓝 (P.bin i).width) := by simpa using tendsto_const_nhds.sub vanish
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le small tendsto_const_nhds
  · intro t
    have le := (P.exact_bounds (pow_pos (by omega : 0 < R) t) i).2
    push_cast at le
    exact sub_le_iff_le_add.mpr le
  exact fun t => (P.exact_bounds (pow_pos (by omega : 0 < R) t) i).1

end Partition
end
end RAMLib.Random
