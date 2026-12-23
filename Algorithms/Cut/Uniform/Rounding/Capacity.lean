import Algorithms.Machine.IntegerSearch.Quantize
import Algorithms.Cut.Uniform.Reference.Theory.Generated

/-! Compute both capacities used by the game from one original edge
and the two clipping thresholds, without a rounding instruction. -/
noncomputable section
namespace UniformCut.RAM
open Sides RAMLib RAMLib.Algebraic.IntegerSearch Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

theorem capacity_call {r : ℕ} {s : Data real r} {slots : Fin 7 ↪ Fin r} {arg low high : Fin r}
    (w : ℕ) (cert : Clipping.Certificate vs es src dst u t F) (e : E)
    (input : s.regs arg = .inr (u e)) (a : s.regs low = .inr (Clipping.floor vs t))
    (b : s.regs high = .inr (Clipping.ceiling vs es t)) (lo : low ≠ arg) (hi : high ≠ arg)
    (safe : ∀ i, arg ≠ slots i) :
    ∃ d, ExecWithin w (quantize slots arg low high) s d (16+11*(1+8*Work.bits vs.length)) ∧
      d.regs arg = .inr (Clipping.clip vs es t u e) ∧
      d.regs (slots 3) = .inr ((Work.roundedNetwork src dst cert).cap e) ∧
      Frame {arg,slots 0,slots 1,slots 2,slots 3,slots 4,slots 5,slots 6} ∅ s d := by
  obtain ⟨pos,le⟩ := Clipping.endpoints cert
  have eq : min (max (u e) (Clipping.floor vs t)) (Clipping.ceiling vs es t) =
      Clipping.clip vs es t u e := by
    unfold Clipping.clip
    split_ifs <;> order
  have run := quantize_spec (u := slots) w input a b pos lo hi safe
  dsimp only at run
  rw [eq,div_eq_mul_inv,mul_comm] at run
  let x := (Clipping.floor vs t)⁻¹ * Clipping.clip vs es t u e
  let j := Routing.integerCapacity vs es t u e
  have ceilEq : ⌈x⌉₊ = j := by
    obtain ⟨_,_,lower,upper⟩ := Routing.round_spec (Routing.limit vs es)
      (Routing.clipped_range cert e).1 (Routing.clipped_range cert e).2
    change x ≤ (j:ℝ) at lower
    change (j:ℝ) < x+1 at upper
    refine le_antisymm (Nat.ceil_le.mpr lower) (Nat.le_of_lt_succ ?_)
    have h := Nat.le_ceil x
    exact_mod_cast (show (j:ℝ) < (⌈x⌉₊:ℝ)+1 by linarith)
  rw [ceilEq] at run
  obtain ⟨d,exec,clipped,rounded,frame⟩ := run
  refine ⟨d,exec.within.mono ?_,clipped,rounded,frame⟩
  have size : Nat.clog 2 j ≤ 1+8*Work.bits vs.length := by
    apply Nat.clog_le_of_le_pow
    apply (Routing.integer_range cert e).2.trans
    calc
      _ ≤ 2 * vs.length^2 * vs.length^6 := by unfold Routing.limit; gcongr; exact cert.length_bound
      _ = 2 * vs.length^8 := by ring
      _ ≤ 2 * (2^Work.bits vs.length)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Work.width _).le _)
      _ = _ := by rw [pow_add,pow_one,mul_comm 8,pow_mul]
  unfold ceilCost
  split <;> omega

end UniformCut.RAM
