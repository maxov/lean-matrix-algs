import Algorithms.Matrix.Rational.Kernel

/-! Callable two-vector solve. The caller may have constructed the
matrix and both right-hand sides earlier in the same run. The inverse
is computed once and both outputs are adjacent in memory. -/
namespace MatrixAlgorithms.Rational
open MatrixAlgorithms.Elimination
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Algebraic.Rational
noncomputable section

variable {w : ℕ} {s : Data (ordered ℚ) 24}

theorem pair_call (a : Two ℚ) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 ((twoEnc ℚ).encode a))
    (fit : pairBase a.n + scratch a.n + 2 + a.n < 2^w) :
    ∃ t, Exec w (block pairProgram) s t (pairTime a.n) ∧
      slice 23 pairEnc w (solutions a) t ∧
      UnchangedOutside s t (pairBase a.n) (scratch a.n+2+a.n) := by
  have ready : pairReady w (two a) (data s) := by
    refine ⟨cast_word zero,?_,fit⟩
    rw [two_cast]
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map,mem,cells i hi]
  obtain ⟨b,run,answer,rest⟩ := pair_spec ready
  obtain ⟨t,call,rfl⟩ := reflectExec run
  obtain ⟨p,ptr,ok,len,out,valid⟩ := answer
  rw [solutions_cast,List.length_map] at len
  rw [solutions_cast] at out valid
  refine ⟨_,call,⟨p,injective ptr,ok,len,?_,?_⟩,outside rest⟩
  · intro i hi
    apply injective
    have e := out i (by rw [List.length_map]; exact hi)
    rw [List.getElem_map] at e
    exact e
  · intro v hv
    simpa only [fits] using valid (value v) (List.mem_map_of_mem hv)

end
end MatrixAlgorithms.Rational
