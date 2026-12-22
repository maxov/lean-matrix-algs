module

public import AlgorithmMath.Foundations.Probability.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fair bits in most significant first order. A certified value survives
all refinements. Thus the limiting law gives the exact output law of
the sampler that stops on the first unambiguous prefix. -/
@[expose] public section
namespace RAMLib.Random
open Finset Filter Topology
noncomputable section

abbrev Bits (b : ℕ) := Fin b → Bool

def binary : (b : ℕ) → Bits b ≃ Fin (2^b)
  | 0 => ⟨fun _ => ⟨0,by decide⟩,fun _ i => Fin.elim0 i,
      fun _ => by ext i; exact Fin.elim0 i,fun j => by ext; have := j.isLt; simp at *⟩
  | b+1 => (Fin.snocEquiv (fun _ : Fin (b+1) => Bool)).symm.trans <|
      (Equiv.prodComm _ _).trans <| (Equiv.prodCongr (binary b) finTwoEquiv.symm).trans <|
      finProdFinEquiv.trans (finCongr (pow_succ 2 b).symm)

theorem binary_step {b : ℕ} (x : Bits (b+1)) :
    (binary (b+1) x).val = 2*(binary b (fun i => x i.castSucc)).val +
      (x (Fin.last b)).toNat := by
  rw [binary]
  change (finTwoEquiv.symm (x (Fin.last b))).val +
      2*(binary b (fun i => x i.castSucc)).val = _
  rw [add_comm]
  cases x (Fin.last b) <;> rfl

namespace Partition
variable {β : Type} [Fintype β] (P : Partition β)

def sample {b : ℕ} (x : Bits b) := P.certify (binary b x)

theorem stable {b : ℕ} (x : Bits (b+1)) (i : β)
    (hit : P.sample (b := b) (fun j => x j.castSucc) = some i) :
    P.sample x = some i := by
  obtain ⟨lo,hi⟩ := (P.certified _ _).mp hit
  apply (P.certified _ _).mpr
  have h : ((x (Fin.last b)).toNat:ℝ) ≤ 1 := by cases x (Fin.last b) <;> norm_num
  refine ⟨lo.trans ?_,le_trans ?_ hi⟩
  · unfold point
    rw [binary_step]
    push_cast
    rw [pow_succ]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (x (Fin.last b)).toNat]
  unfold edge
  rw [binary_step]
  push_cast
  rw [pow_succ]
  field_simp
  linarith

variable [DecidableEq β]

theorem sampler_law (b : ℕ) (y : Option β) :
    mass (P.sample (b := b)) y = mass (P.certify (R := 2^b)) y :=
  mean_equiv (binary b) fun _ => rfl

theorem exhausted (b : ℕ) :
    mass (P.sample (b := b)) none ≤ Fintype.card β * (2 / (2:ℝ)^b) := by
  rw [sampler_law]
  have total := mass_sum (P.certify (R := 2^b))
  rw [Fintype.sum_option] at total
  have loss := sum_le_sum (s := univ) fun i _ => (P.exact_bounds (Nat.two_pow_pos b) i).2
  rw [P.total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at loss
  push_cast at loss
  linarith

/-- Exact, including non-dyadic weights. -/
theorem exact_law (i : β) :
    Tendsto (fun b => mass (P.sample (b := b)) (some i)) atTop (𝓝 (P.bin i).width) := by
  have vanish := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)
  have small : Tendsto (fun b => (P.bin i).width - 2/(2:ℝ)^b) atTop
      (𝓝 (P.bin i).width) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (P.bin i).width)).sub (vanish.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le small tendsto_const_nhds
  · intro b
    dsimp only
    rw [sampler_law]
    have := (P.exact_bounds (Nat.two_pow_pos b) i).2
    push_cast at this
    linarith
  intro b
  dsimp only
  rw [sampler_law]
  exact (P.exact_bounds (Nat.two_pow_pos b) i).1

theorem almost_sure :
    Tendsto (fun b => mass (P.sample (b := b)) none) atTop (𝓝 0) := by
  have vanish := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)
  have h : Tendsto (fun b => (Fintype.card β : ℝ) * (2/(2:ℝ)^b)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (vanish.const_mul 2).const_mul (Fintype.card β : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => mass_nonneg _ _) P.exhausted

end Partition
end
end RAMLib.Random
