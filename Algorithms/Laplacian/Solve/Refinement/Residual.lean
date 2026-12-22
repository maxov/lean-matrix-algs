import Algorithms.Laplacian.Solve.Refinement.ResidualProduct

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {s t : D} {w n p q u : ℕ} {τ : ℝ} {a : Problem}

def checkedEnc : ValueEncoding real (List ℝ × Bool) := encProd vectorEnc encBool

def verdict (a : Problem) (y : Vec a.n) (τ : ℝ) :=
  decide (distance (a.A *ᵥ y) a.b ≤ τ*τ)

def verify : Block := .seq residualProduct residualScore

def checkTime (n m : ℕ) := 27*n+38*m+59

theorem verify_spec {y : Vec a.n} (sys : OutputsSlice s.mem 0 (enc.encode a))
    (ptr : s.regs 17 = .inl p) (data : OutputsSlice s.mem p (vectorEnc.encode (List.ofFn y)))
    (target : s.mem (thresholdAt p a.n) = .inr τ)
    (sep : cache a ≤ p) (fit : thresholdAt p a.n < 2^w) :
    ∃ t, ExecWithin w verify s t (checkTime a.n a.m) ∧
      slice 17 checkedEnc w (List.ofFn y,verdict a y τ) t ∧
      (∀ j, j < p+1+a.n → t.mem j = s.mem j) := by
  have low : 1 ≤ cache a := Nat.succ_pos _
  obtain ⟨d,run,one,dim,dst,rhs,ret,limit,prod,old⟩ :=
    residualProduct_spec sys ptr (vector_slice.mp data).2 target sep fit
  have endAt : LapMatrix.rhs false a.n a.m+a.n+1 = cache a := rfl
  have right : Holds d (LapMatrix.rhs false a.n a.m) a.b := fun i =>
    (old _ (by omega)).trans ((unpack a sys).2.1 i)
  unfold thresholdAt at fit
  have wide : 1 < 2^w := by omega
  obtain ⟨t,score,out,ptr',mem⟩ := residualScore_spec one dim dst rhs limit prod right
    (by omega) (by omega : p+1+a.n+a.n < 2^w) wide
  have save (j) (hj : j < p+1+a.n) := (mem j hj.ne).trans (old j hj)
  refine ⟨_,(run.seq score).mono (by unfold checkTime; omega),
    ⟨p,ptr'.trans ret,by omega,?_,?_,?_⟩,save⟩
  · change p+(vectorEnc.encode (List.ofFn y) ++ encBool.encode (verdict a y τ)).length ≤ _
    rw [List.length_append,vector_length,encBool_encode,List.length_singleton]
    omega
  · apply joinSlices (l := vectorEnc.encode (List.ofFn y)) (r := encBool.encode (verdict a y τ))
    · exact keepSlice data (fun j hj => save _ (by rw [vector_length] at hj; omega))
    rw [vector_length,encBool_encode,outputsSlice_cons,show p+(a.n+1) = p+1+a.n by omega]
    exact ⟨out,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  change ∀ v ∈ vectorEnc.encode (List.ofFn y) ++ encBool.encode (verdict a y τ), admissible w v = true
  rw [vector_cells,encBool_encode]
  intro v hv
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hv
  rcases hv with (rfl|⟨i,rfl⟩)|rfl
  · exact decide_eq_true (by omega : a.n < 2^w)
  · rfl
  exact decide_eq_true (show (verdict a y τ).toNat < 2^w by cases verdict a y τ <;> simp [wide])

end
end GraphAlgorithms.Refinement
