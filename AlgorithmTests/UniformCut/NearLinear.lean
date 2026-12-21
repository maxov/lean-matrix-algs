import SparsestCut.Uniform.Solver.NearLinearWork
import AlgorithmTests.UniformCut.Trial

/-! Check the new schedule at both small and large dimensions. These
evaluate bounds symbolically, without enumerating the ticket space. -/
namespace UniformCut.TrialChecks
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence GraphAlgorithms.Elim SparseChecks UniformCut.RAM

private theorem three : Nat.clog 2 3 = 2 :=
  le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
    ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^1 < 3))

private theorem eight : Nat.clog 2 8 = 3 :=
  le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
    ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^2 < 8))

theorem chain_limits : logCopies 3 8 = 36864 ∧ checkedLimit 3 2 8 9 = 22449020158 := by
  have copies : Nat.clog 2 184320 = 18 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^17 < 184320))
  norm_num [checkedLimit,solveLimit,logCopies,drawLimit,levels,Machine.fixed,
    Machine.initTime,Pool.Machine.fee,rate,three,eight,copies,queryTime,Refinement.cost,Refinement.stepCost,checkTime_eq]

theorem chain_log_trial (B : Incidence.Bins) :
    Incidence.trial B chain 1 box.pos (logCopies_pos 3 8) (fun w =>
      failureIndicator (Checked chain 1 9 (logCopies 3 8)
        (solveLimit 3 2 (logCopies 3 8) 8 9) 1 (1/8) w)) ≤ 1/4 := by
  have edges : ∀ i, chain.src i ≠ chain.dst i := by decide
  have prec : ((2:ℝ)^9)⁻¹ ≤ SDD.tolerance (List.finRange 2) 1 1 1 1 (1/8) := by
    norm_num [SDD.tolerance,SDD.upper]
  have h := checked_near_trial chain B box edges (by decide : 0 < 8)
  refine (Incidence.failure_mono B chain 1 box.pos (logCopies_pos 3 8) ?_).trans
    (h.trans (by norm_num))
  exact fun _ ok => ok 9 1 (1/8) zero_le_one (by norm_num) prec

theorem large_split : logCopies 65536 8 = 409600 ∧ replication 65536 8 = 71304256 := by
  have big : Nat.clog 2 65536 = 16 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide : 2^15 < 65536))
  norm_num [logCopies,levels,replication,eight,big]

theorem empty_limits : logCopies 0 1 = 1024 ∧ nearWork 0 0 1 0 = 1 := by
  norm_num [logCopies,levels,nearWork]

end
end UniformCut.TrialChecks
