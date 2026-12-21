import MatrixAlgorithms.Banked.WireDot

namespace BitComplexity.Wire
open RealRAM

def division : Program :=
  .seq (.store 2 (.lit 0) (.div (.load 1 (.lit 0)) (.load 1 (.lit 1))))
    (.branch (.below (.load 2 (.lit 0)) (.one))
      (.storeNat 0 (.lit 0) (.lit 1)) (.storeNat 0 (.lit 0) (.lit 0)))

def fractions : Store := ([],[((1,0),((2,0),2)),((1,1),((5,0),6))])

theorem fractionRun :
    ∃ s l k, Certificate (compiler division).proc.code (encode fractions) (encode s) l k ∧
      k ≤ limit (compiler division).proc.code (encode fractions).length ∧
      Q.den (lookup (Q.ofNat 0) (2,0) s.2) = 15 ∧
      (decode s).scalar 2 0 = 14/15 ∧ (decode s).nat 0 0 = 1 := by
  obtain ⟨l,k,h⟩ := certify (compiler division).proc fractions
  refine ⟨_,l,k,h,h.measured.trans (h.static _ le_rfl),?_⟩
  have e : (compiler division).eval fractions =
      saveN (saveQ fractions 2 0 ((14,0),14)) 0 0 1 := by decide +kernel
  rw [e]
  exact ⟨rfl,by change Q.val ((14,0),14) = _; norm_num [Q.val,Q.num,Q.den],rfl⟩

theorem empty :
    ∃ v l k, Certificate genericDot.proc.code (encode (dotInput (n := 0) 0 0)) (encode v) l k ∧
      k ≤ dotBudget 0 0 ∧ Q.val v = 0 := by
  simpa [BitComplexity.IntegerDot.dot] using compiledDot (b := 0) (n := 0) (x := 0) (y := 0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem cancel :
    ∃ v l k, Certificate genericDot.proc.code
      (encode (dotInput (n := 2) ![2,-2] ![-3,-3])) (encode v) l k ∧
      k ≤ dotBudget 2 2 ∧ Q.val v = 0 := by
  simpa [BitComplexity.IntegerDot.dot,Fin.sum_univ_two] using compiledDot (b := 2) (n := 2)
    (x := ![2,-2]) (y := ![-3,-3]) (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> decide)

end BitComplexity.Wire
