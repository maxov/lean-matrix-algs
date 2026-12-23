import Algorithms.Solvers.SDP.Theory.Certificate
import Mathlib.Topology.Sion
import Mathlib.Tactic.LinearCombination

/-! The box-constrained, trace-bounded game has an exact saddle point
even if the original pencil has no feasible point. -/
noncomputable section
namespace MatrixAlgorithms.SDP
open Matrix Set
open scoped MatrixOrder

variable {d n : ℕ} {R S : ℝ}

theorem entry_bound {M : Block n ℝ} (pos : M.PosSemidef) (i j : Fin n) :
    |M i j| ≤ M.trace := by
  have diag (k : Fin n) : M k k ≤ M.trace :=
    Finset.single_le_sum (f := fun k => M k k) (fun k _ => pos.diag_nonneg)
      (Finset.mem_univ k)
  have sym := pos.isHermitian.apply i j
  have a := pos.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := pos.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial,add_dotProduct,sub_dotProduct,mulVec_add,mulVec_sub,
    dotProduct_add,dotProduct_sub,single_dotProduct,mulVec_single, MulOpposite.op_one,
    one_smul,one_mul,Matrix.col_apply] at a b sym
  rw [abs_le]
  constructor <;> linarith only [a,b,sym,diag i,diag j]

def box (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) := {x | InBox R x}

def multipliers (n : ℕ) (S : ℝ) : Set (Block n ℝ) :=
  {Y | Y.PosSemidef ∧ Y.trace ≤ S}

private theorem box_eq (d : ℕ) (R : ℝ) :
    box d R = Icc (fun _ => -R) (fun _ => R) := by
  ext
  simp [box,InBox,abs_le,Pi.le_def,forall_and]

theorem box_convex (d : ℕ) (R : ℝ) : Convex ℝ (box d R) := by
  rw [box_eq]
  exact convex_Icc _ _

theorem box_compact (d : ℕ) (R : ℝ) : IsCompact (box d R) := by
  rw [box_eq]
  exact isCompact_Icc

theorem multipliers_convex (n : ℕ) (S : ℝ) : Convex ℝ (multipliers n S) := by
  intro Y hY Z hZ a b ha hb sum
  obtain ⟨p,y⟩ := hY
  obtain ⟨q,z⟩ := hZ
  refine ⟨(p.smul ha).add (q.smul hb),?_⟩
  rw [trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left y ha) (mul_le_mul_of_nonneg_left z hb)).trans
    (by rw [← add_mul,sum,one_mul])

theorem multipliers_compact (n : ℕ) (S : ℝ) : IsCompact (multipliers n S) := by
  have compact : IsCompact {Y : Block n ℝ | ∀ i, Y i ∈ box n S} :=
    isCompact_pi_infinite (s := fun _ : Fin n => box n S) (fun _ => box_compact n S)
  refine compact.of_isClosed_subset ?_ fun Y hY i j => (entry_bound hY.1 i j).trans hY.2
  simp only [multipliers,← nonneg_iff_posSemidef,Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_id.matrix_trace continuous_const)

namespace Pencil
variable (P : Pencil d n) (c : Fin d → ℝ)

private theorem convex_payoff (Y : Block n ℝ) :
    ConvexOn ℝ (box d R) (fun x => P.payoff c x Y) := by
  refine ⟨box_convex ..,?_⟩
  intro x _ z _ a b _ _ h
  simp only [payoff_eq,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply le_of_eq
  linear_combination (Y * P.base.map (Rat.castHom ℝ)).trace * h

private theorem concave_payoff (x : Fin d → ℝ) :
    ConcaveOn ℝ (multipliers n S) (P.payoff c x) := by
  refine ⟨multipliers_convex ..,?_⟩
  intro Y _ Z _ a b _ _ h
  simp only [payoff,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul]
  apply le_of_eq
  linear_combination (c ⬝ᵥ x) * h

theorem saddle (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ x ∈ box d R, ∃ Y ∈ multipliers n S,
      IsSaddlePointOn (box d R) (multipliers n S) (P.payoff c) x Y := by
  refine Sion.exists_isSaddlePointOn ⟨0,fun i => by simp [hR]⟩
    (box_convex ..) (box_compact ..) (fun Y _ => ?_)
    (fun Y _ => (P.convex_payoff c Y).quasiconvexOn)
    (multipliers_convex ..) ⟨0,PosSemidef.zero,by simpa using hS⟩
    (multipliers_compact ..) (fun x _ => ?_) (fun x _ => (P.concave_payoff c x).quasiconcaveOn)
  · simp only [payoff_eq]
    exact (continuous_const.add (continuous_const.dotProduct continuous_id)).continuousOn.lowerSemicontinuousOn
  · exact (continuous_const.sub (continuous_id.mul continuous_const).matrix_trace).continuousOn.upperSemicontinuousOn

private theorem trace_test (x : Fin d → ℝ) (hS : 0 < S) (t : ℝ)
    (test : ∀ Y ∈ multipliers n S, P.payoff c x Y ≤ c ⬝ᵥ x + S*t) :
    (P.value x + t • (1 : Block n ℝ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · simp [IsHermitian,conjTranspose_eq_transpose_of_trivial,P.value_symm]
  by_cases z : v = 0
  · simp [z]
  have hp : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp z))
  have pp : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have inSet : (S / (v ⬝ᵥ v)) • vecMulVec v v ∈ multipliers n S := by
    refine ⟨pp.smul (div_nonneg hS.le hp.le), ?_⟩
    rw [trace_smul,trace_vecMulVec,smul_eq_mul,div_mul_cancel₀ _ hp.ne']
  have h := test _ inSet
  rw [payoff,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm,mul_vecMulVec,
      trace_vecMulVec,dotProduct_comm (P.value x *ᵥ v) v] at h
  rw [star_trivial,add_mulVec,dotProduct_add,Matrix.smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul]
  apply nonneg_of_mul_nonneg_left _ hS
  field_simp at h
  linarith only [h]

/-- No feasibility or regularity assumption on the pencil is needed.
This point is real and the slack can be positive. -/
theorem exists_certificate_zero (hR : 0 ≤ R) (hS : 0 < S) :
    ∃ x t Y, P.Certificate c R S 0 x t Y := by
  obtain ⟨x,bx,Y,⟨py,cap⟩,h⟩ := P.saddle c hR hS.le
  obtain ⟨z,bz,eq⟩ := P.lower_eq c hR Y
  have bound (Z) (hz : Z ∈ multipliers n S) : P.payoff c x Z ≤ P.lower c R Y :=
    (h z bz Z hz).trans_eq eq
  have weak : c ⬝ᵥ x ≤ P.lower c R Y := by
    simpa [payoff] using bound 0 ⟨PosSemidef.zero,by simpa using hS.le⟩
  let t := (P.lower c R Y - c ⬝ᵥ x) / S
  have gap : c ⬝ᵥ x + S*t = P.lower c R Y := by
    unfold t
    rw [mul_div_cancel₀ _ hS.ne']
    ring
  refine ⟨x,t,Y,bx,div_nonneg (sub_nonneg.mpr weak) hS.le,
    P.trace_test c x hS t ?_,py,cap,by rw [gap,add_zero]⟩
  rw [gap]
  exact bound

end Pencil
end MatrixAlgorithms.SDP
