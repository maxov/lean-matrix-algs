import Applications.Discrepancy.Gaussian.Sampling.Output

/-! Through-halt complexity of characteristic sampling on the
original Gaussian-rational matrix. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def program : Prog := .seq generate finish
def budget (n : ℕ) := (12+(8+cost n))+3

def entryRep : Rep Q 48 Request := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode x) ∧ endPtr x.n < 2^w

theorem program_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : endPtr n < 2^w) :
    ∃ t, ExecWithin w program s t (budget n) ∧ Header t n ∧ slice 46 enc w (parts (samples A)) t := by
  obtain ⟨a,run,h⟩ := generate_spec (A := A) zero cells fit
  obtain ⟨t,write,g,out⟩ := finish_spec h fit
  exact ⟨_,run.seq write.within,g,out⟩

theorem realizes : Realizes program entryRep (slice 46 enc) (fun x => parts (samples x.A))
    (fun x => budget x.n) (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,fit⟩
  obtain ⟨t,run,_,out⟩ := program_spec (A := A) zero cells fit
  exact ⟨_,run,out,trivial⟩

theorem time (n : ℕ) : budget n+1 = (n+1)*(16*n^3+21*n^2+35*n+25)+26 := by
  unfold budget cost sampleCost shiftCost loopCost
  ring

theorem pc : program.size < 2^10 := by decide

theorem room (hw : Cslib.WordRAM.logWidth 10 n ≤ w) : endPtr n < 2^w := by
  have h := MatrixAlgorithms.Elimination.square_space (n := n) (w := w)
    ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 10)).trans hw)
  unfold endPtr dstIm dstRe srcIm start imagBase secondHead realBase first work imag gridEnd
    MatrixAlgorithms.Elimination.lastCell
  ring_nf at h ⊢
  omega

theorem samples_work : UniformComputableInOLogWord input enc (fun x => parts (samples x.A))
    Request.n (fun n => (n+1)^4) := by
  apply realizes.work (by decide) pc (by decide : 0 < 51)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
  · intro x; rw [time]; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 10 n ≤ w) :
    ∃ t, ExecutesSlice w (program.program 46) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (enc.encode (parts (samples A))) t ∧ t ≤ (n+1)*(16*n^3+21*n^2+35*n+25)+26 := by
  rw [← time]
  exact realizes.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
