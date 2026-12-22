import Algorithms.Matrix.DotProduct.Time

/-! The original three wire tests, including the exact unreduced
fraction and the comparison flag in the final dictionary. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

def division : Program M 4 :=
  [.op (.alu .div 0 ![0,1]),.op (.store 2 0),.op (.alu .toField 1 ![3]),
   .branch (.test .lt ![0,1]) 6,.op (.store 3 2),.halt 2,.op (.store 3 3),.halt 2]

def fractions : Cursor :=
  (0,[(0,field ((2,0),2)),(1,field ((5,0),6)),(2,word 0),(3,word 1)],[])

theorem fractionRun :
    ∃ z : Cursor, Priced (whole division) (encode fractions) (encode z)
        (wholeBudget division 6 (encode fractions).length) ∧
      Q.den (read z.2.2 0).2.2 = 15 ∧ val (read z.2.2 0) = .inr (14/15) ∧
      val (read z.2.2 1) = .inl 1 := by
  let ratio := field ((14,0),14)
  let a := set fractions.2 0 ratio
  let b := write a 0 ratio
  let c := set b 1 (field (Q.ofNat 1))
  let d := write c 1 (word 1)
  obtain ⟨_,init⟩ := dispatch_run (show dispatch division 0 fractions = (true,1,a) by rfl)
  obtain ⟨_,save⟩ := dispatch_run (show dispatch division 0 (1,a) = (true,2,b) by rfl)
  obtain ⟨_,one⟩ := dispatch_run (show dispatch division 0 (2,b) = (true,3,c) by rfl)
  obtain ⟨_,test⟩ := dispatch_run (show dispatch division 0 (3,c) = (true,6,c) by
    change (true,if compare .lt ratio (field (Q.ofNat 1)) then 6 else 4,c) = _
    norm_num [compare,ratio,field,Q.val,Q.num,Q.den,Q.ofNat])
  obtain ⟨_,flag⟩ := dispatch_run (show dispatch division 0 (6,c) = (true,7,d) by rfl)
  obtain ⟨_,stop⟩ := dispatch_run (show dispatch division 0 (7,d) = (false,2,d) by rfl)
  have h := Paid.Bounded.loop init (.loop save (.loop one (.loop test
    (.loop flag (.loop stop .stop)))))
  refine ⟨(2,d),priced_trace (Proc.self _) (Proc.self _) fractions h le_rfl le_rfl,rfl,?_,rfl⟩
  change Sum.inr (α := ℕ) (Q.val ((14,0),14)) = .inr (14/15)
  norm_num [Q.val,Q.num,Q.den]

theorem empty :
    ∃ v, Q.val v = 0 ∧ Priced genericDot (encode (dotInput (n := 0) 0 0)) (encode v)
      (dotBudget 0 0) := by
  simpa [IntegerDot.dot] using compiledDot (b := 0) (n := 0) (x := 0) (y := 0)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem cancel :
    ∃ v, Q.val v = 0 ∧ Priced genericDot
      (encode (dotInput (n := 2) ![2,-2] ![-3,-3])) (encode v) (dotBudget 2 2) := by
  simpa [IntegerDot.dot,Fin.sum_univ_two] using compiledDot (b := 2) (n := 2)
    (x := ![2,-2]) (y := ![-3,-3]) (by intro i; fin_cases i <;> decide)
      (by intro i; fin_cases i <;> decide)

end
end BitComplexity.Wire.RAM
