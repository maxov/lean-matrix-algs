import MatrixAlgorithms.PivotLoop

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

def success (A : Mat n n) : ℝ := if A.det = 0 then 0 else 1

theorem result {z : ℝ} (good : z ≠ 0 → Reduced A X n) (unit : IsUnit A.det → z ≠ 0) :
    z/z = success A ∧ (z/z) • flat X = flat A⁻¹ := by
  by_cases hz : z = 0
  · have singular := mt unit (not_not.mpr hz)
    have det : A.det = 0 := by simpa [isUnit_iff_ne_zero] using singular
    rw [success,ite_eq_left det,Matrix.nonsing_inv_apply_not_isUnit A singular,hz,zero_div,
      zero_smul]
    exact ⟨rfl,rfl⟩
  · have h := good hz
    rw [div_self hz,success,ite_eq_right h.isUnit.ne_zero,one_smul,finish h.isUnit h]
    exact ⟨rfl,rfl⟩

/-- Multiplying by the success bit clears the answer on singular inputs.
The diagonal product is normalized with a guarded division, also for n=0. -/
def inverse : Block := .seq reduceAll (.seq (checkedDiv 7 7 11) Kernel.scale)

def invTime (n : ℕ) := 48*n^3+23*n^2+23*n+18

structure Output (A : Mat n n) (q p : ℕ) (s : D) : Prop extends Input n q p s where
  base : s.regs 4 = .inl p
  flag : s.regs 7 = .inr (success A)
  data : Holds s p (flat A⁻¹)

theorem inverse_spec (sp : Space w n q p) (h : Input n q p s) (input : Holds s q (flat A)) :
    ∃ t, Exec w inverse s t (invTime n) ∧ Output A q p t ∧ Outside s t p (scratch n) := by
  obtain ⟨d,run,rest,z,X,g,data,good,unit⟩ := reduce_spec sp h input
  obtain ⟨e,div,val,_,frame⟩ := checkedDiv_spec (flag := 11) w g.prod g.prod (by decide) (by decide)
  have head : Input n q p e :=
    ⟨⟨(frame.reg 1 (by decide)).trans g.one,(frame.reg 2 (by decide)).trans g.len⟩,
      (frame.reg 5 (by decide)).trans g.mat,(frame.reg 6 (by decide)).trans g.inv,
      (frame.reg 14 (by decide)).trans g.dim⟩
  have base := (frame.reg 4 (by decide)).trans g.base
  have room := sp.fits.2.2.1
  have fit : p+n*n ≤ 2^w := by unfold colBase at room; omega
  obtain ⟨t,scale,_,out,keep,last⟩ := scale_spec head.toBounds base val sp.fits.2.1 fit
    (x := flat X) (fun i => (congrFun frame.mem_eq _).trans (data i))
  obtain ⟨flag,eq⟩ := result good unit
  rw [eq] at out
  rw [flag] at val
  have time : invTime n = reductionTime n+(4+(1+(n*n*8+2))) := by
    unfold invTime reductionTime stageTime
    ring
  rw [time]
  refine ⟨_,run.seq (div.seq scale),⟨⟨⟨(keep 1 (by decide)).trans head.one,
    (keep 2 (by decide)).trans head.len⟩,(keep 5 (by decide)).trans head.mat,
    (keep 6 (by decide)).trans head.inv,(keep 14 (by decide)).trans head.dim⟩,
    (keep 4 (by decide)).trans base,(keep 7 (by decide)).trans val,out⟩,?_⟩
  intro j hj
  unfold scratch at hj
  exact (last _ (by omega)).trans ((congrFun frame.mem_eq _).trans (rest _ (by unfold scratch; omega)))

/-- The machine returns the executable ordered-field function on all inputs. -/
theorem Output.agrees (out : Output A q p t) : Holds t p (flat (gaussJordan A)) := by
  rw [gaussJordan_eq]
  exact out.data

end
end MatrixAlgorithms.Elimination
