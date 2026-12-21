import SparsestCut.Uniform.Solver.CheckedTrial
import AlgorithmTests.UniformCut.Sparse

/-! Unit shifts on a path with a degree-two middle vertex. This input
fails the fast diagonal preconditioner's hypothesis (needs_other_factor). -/
namespace UniformCut.TrialChecks
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence GraphAlgorithms.Elim SparseChecks
open UniformCut.RAM

theorem box : SDD.Bounds (1 : Vec 3) chain.weight 1 1 1 :=
  ⟨one_pos,one_pos,zero_le_one,fun _ => ⟨le_rfl,le_rfl⟩,fun i => ⟨chain.nonneg i,le_rfl⟩⟩

theorem chain_cost : allowance 3 2 352 9 = 22323967 ∧ Machine.overhead 3 2 = 223 := by
  have three : Nat.clog 2 3 = 2 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^1 < 3))
  have copies : Nat.clog 2 1760 = 11 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^10 < 1760))
  norm_num [allowance,drawAllowance,Machine.fixed,Machine.initTime,Pool.Machine.fee,
    rate,three,copies,queryTime,Refinement.cost,Refinement.stepCost,checkTime_eq]

/-- The exact harmonic sum gives risk 44/r. Failure includes exceeding
178591736 solve steps plus 223 verification steps, rejection, or missing
nine bits of relative accuracy on any RHS in the Euclidean unit ball. -/
theorem chain_trial (B : Incidence.Bins) :
    Incidence.trial B chain 1 box.pos (by decide : 0 < 352) (fun w =>
      failureIndicator (Checked chain 1 9 352 178591736 1 (1/8) w)) ≤ 1/4 := by
  have edges : ∀ i, chain.src i ≠ chain.dst i := by decide
  have prec : ((2:ℝ)^9)⁻¹ ≤ SDD.tolerance (List.finRange 2) 1 1 1 1 (1/8) := by
    norm_num [SDD.tolerance,SDD.upper]
  refine (Incidence.failure_mono B chain 1 box.pos (by decide : 0 < 352)
    (fun _ => checked_of_solves chain box edges zero_le_one (by norm_num) prec)).trans ?_
  refine (solve_failure chain B box (by decide : 0 < 352) 9 178591736 (by decide)).trans ?_
  rw [chain_cost.1]
  norm_num [risk,harmonic]

end
end UniformCut.TrialChecks
