import GraphAlgorithms.Sampled.Online.Setup.Execution

/-! Bound the exact instruction plans, including both memories and
the optional output on expiry. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

variable {r k p : ℕ} {src : Online.Source} {plan : Plan}

def loadFactor (src : Online.Source) (p : ℕ) := 1+src.cost+p

structure Charges (src : Online.Source) (n M p : ℕ) (plan : Plan) : Prop where
  fixed : plan.base+src.cost+Fallback.time n ≤ 3000*loadFactor src p*M
  unit : plan.perDraw+21 ≤ 500*loadFactor src p

theorem setup_bound (hn : 1 < n) (m : ℕ) (δ ε : ℝ) (he : 0 < η) :
    prefixTime n m δ η ε ≤ 300*((m+n)*copies n δ η)+4*precision ε := by
  let M := (m+n)*copies n δ η
  let l := levels n (confidence n δ)
  have size : m+n ≤ M := Nat.le_mul_of_pos_right _ (pos n δ he)
  have a : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa)
  have d : ⌈δ⌉₊ ≤ exponent n δ := (Nat.le_mul_of_pos_right _ a).trans (Nat.le_add_left _ _)
  have c : 0 < ⌈η⁻¹⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hl : 0 < l := levels_pos _ _
  have cl : ⌈η⁻¹⌉₊ ≤ copies n δ η :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < l^2)))
  have ll : l ≤ copies n δ η :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have rm : copies n δ η ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have lg : Nat.clog 2 (M+1) ≤ M+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have e : l = _ := levels_eq n δ
  unfold prefixTime bits digits
  change 120 + 4*(_ + Nat.clog 2 (M+1) + (10+_+3*Nat.clog 2 (M+1))) ≤ 300*M+_
  omega

theorem charges (hn : 1 < n) (hr : 0 < r)
    (fixed : plan.base ≤ 300*((m+n)*r)+4*p+(factorPlan src n m r).base+Refinement.cost n m 0 p)
    (unit : plan.perDraw ≤ (factorPlan src n m r).perDraw+4*p*34) :
    Charges src n ((m+n)*r) p plan := by
  constructor
  · have size : m+n ≤ (m+n)*r := Nat.le_mul_of_pos_right _ hr
    have cp := Nat.mul_le_mul_left src.cost size
    have pp := Nat.mul_le_mul_left p size
    have np : p ≤ p*((m+n)*r) := Nat.le_mul_of_pos_right _ (by omega)
    have nc : src.cost ≤ src.cost*((m+n)*r) := Nat.le_mul_of_pos_right _ (by omega)
    apply (Nat.add_le_add_right (Nat.add_le_add_right fixed _) _).trans
    simp only [factorPlan,Exact.fixed,Laplacian.prepTime,initTime,Refinement.cost,Refinement.stepCost,
      Tally.unitTime,Fallback.time,loadFactor]
    nlinarith only [size,cp,pp,np,nc,hn,Nat.zero_le m,Nat.zero_le p,Nat.zero_le src.cost,
      Nat.zero_le (src.cost*m),Nat.zero_le (p*n),Nat.zero_le (p*m)]
  simp only [loadFactor,factorPlan,Tally.unitTime] at unit ⊢
  omega

theorem build_charges (hn : 1 < n) (m : ℕ) (δ : ℝ) (he : 0 < η) (kind : Words.Source) :
    Charges (device kind n m δ η 1) n ((m+n)*copies n δ η) 0 (buildPlan kind n m δ η) := by
  apply charges hn (pos n δ he)
  · have b := setup_bound hn m δ 1 he
    have e : precision 1 = 0 := by norm_num [precision]
    rw [e] at b
    simp only [buildPlan,addTime]
    omega
  simp [buildPlan,addTime]

theorem query_charges (hn : 1 < n) (m : ℕ) (δ ε : ℝ) (kind : Words.Source) :
    Charges (device kind n m δ (1/2) ε) n ((m+n)*copies n δ (1/2))
      (precision ε) (queryPlan kind n m δ ε) := by
  have he : (0:ℝ) < 1/2 := by norm_num
  apply charges hn (pos n δ he)
  · have b := setup_bound hn m δ ε he
    simp only [queryPlan,addTime,solvePlan]
    omega
  exact le_rfl

theorem Charges.envelope (h : Charges src n ((m+n)*r) p plan) (hr : 0 < r) (k : ℕ) :
    plan.meanTime n m r+src.cost+Fallback.time n ≤
        5000*loadFactor src p*((m+n)*r)*(1+Nat.clog 2 n) ∧
    plan.deadline n m r k+src.cost+Fallback.time n ≤
        12000*loadFactor src p*((m+n)*r)*levels n k := by
  let M := (m+n)*r
  let u := loadFactor src p
  have base := h.fixed
  have unit := h.unit
  constructor
  · have b := base.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+Nat.clog 2 n))
    have e := Nat.mul_le_mul_right (meanBound n m r) (show plan.perDraw+7 ≤ 500*loadFactor src p by omega)
    unfold Plan.meanTime meanBound at *
    linarith
  have b := base.trans (Nat.le_mul_of_pos_right _ (levels_pos n k))
  by_cases z : n = 0 ∧ m = 0
  · have := h.fixed
    simp [z.1,z.2,Fallback.time] at this
  have cap : M+1 ≤ 2*M := by
    have : 0 < M := Nat.mul_pos (by omega) hr
    omega
  have e := Nat.mul_le_mul unit (Nat.mul_le_mul_right (levels n k) (Nat.mul_le_mul_left 8 cap))
  unfold Plan.deadline drawLimit
  unfold M at e
  linarith

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
