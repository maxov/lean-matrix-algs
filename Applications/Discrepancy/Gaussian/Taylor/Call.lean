import Applications.Discrepancy.Gaussian.Taylor.Loop

/-! Recover the two read-only arrays from the actual output slice
of interpolation. No coefficients or addresses are external inputs. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def install : Prog :=
  .seq (.op (.alu .wordAdd 36 ![23,35])) <| .seq (.op (.alu .wordAdd 37 ![36,33]))
    (.op (.alu .wordAdd 37 ![37,35]))

theorem install_spec (h : Sampling.Header s n)
    (result : slice 23 Sampling.enc w (Sampling.parts (coeffRun A)) s) :
    ∃ t p q, Exec w install s t 3 ∧ Cache t w p q A := by
  obtain ⟨p,ptr,_,room,cells,_⟩ := result
  rw [Sampling.parts_length] at room
  rw [Sampling.enc,MatrixAlgorithms.Rational.pairEnc,encProd_encode,Sampling.parts] at cells
  obtain ⟨x,y⟩ := splitCells cells
  rw [vectorSlice] at x
  rw [vectorCells,List.length_cons,List.length_ofFn,vectorSlice] at y
  rw [show p+(n+1+1) = p+1+(n+1) by omega] at y
  exact ⟨_,p+1,p+1+(n+1)+1,thenDo 2 (exec_wordAdd ptr h.one (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+1) (v := n+1) rfl (by exact h.len) (by omega))
      (exec_wordAdd (u := p+1+(n+1)) (v := 1) rfl (by exact h.one) (by omega)),
    h.len,h.one,rfl,rfl,by omega,⟨by omega,x.2⟩,by omega,y.2⟩

def build : Prog := .seq Interpolation.program install

theorem build_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ t p q, ExecWithin w build s t (Interpolation.budget n+3) ∧ Cache t w p q A := by
  obtain ⟨fit,room⟩ := Interpolation.space hw
  obtain ⟨a,run,g,out⟩ := Interpolation.program_spec (A := A) zero cells fit room
  obtain ⟨t,p,q,go,h⟩ := install_spec (A := A) g out
  exact ⟨_,_,_,run.seq go.within,h⟩

theorem query_time (n : ℕ) : 1+cost (n+1) = 17*n^2+49*n+37 := by
  unfold cost rate sumCost
  simp only [Nat.sub_zero]; ring

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
