import Algorithms.Matrix.Operator.Service

namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Kernel
noncomputable section

/-- A one-coordinate regression with arbitrary data and a live neighbour. -/
example (d x y : ℝ) :
    let s := ((((((initial [.inl 1,.inr d,.inr x,.inr y]).set 1 (.inl 1)).set 14
      (.inl 1)).set 16 (.inl 0)).set 17 (.inl 2)).set 18 (.inl 4))
    ∃ t, ExecWithin (M := real) 8 (twice diag) s t 49 ∧ t.mem 2 = .inr (d*x) ∧
      t.mem 3 = .inr y ∧ t.mem 4 = .inr (d*(d*x)) := by
  intro s
  have h : Header s 1 := ⟨rfl,rfl,rfl⟩
  have data : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn (![d] : Vec 1))) :=
    vector_slice.mpr ⟨rfl, fun i => by fin_cases i; rfl⟩
  have vec : Holds s 2 (![x] : Vec 1) := fun i => by fin_cases i; rfl
  obtain ⟨t,run,out,request,_,_,frame⟩ := twoQueries (diagonal_map ![d]) h
    (show s.regs 16 = .inl 0 from rfl) (show s.regs 17 = .inl 2 from rfl)
    (show s.regs 18 = .inl 4 from rfl)
    (w := 8) ⟨by rw [vector_length]; decide,by decide,by decide⟩
    (by rw [vector_length]) data vec
  refine ⟨t,run,?_,frame.mem 3 (by decide),?_⟩
  · simpa [Matrix.mulVec_diagonal] using request 0
  · simpa [Matrix.mulVec_diagonal] using out 0

end
end MatrixAlgorithms.Operator
