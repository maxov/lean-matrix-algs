import Applications.Discrepancy.Gaussian.Interpolation.Solve

/-! Complete characteristic polynomial computation, including the
power recurrence, relocation, one shared inverse and both outputs. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def entryRep : Rep Q 48 Request := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode x) ∧
    endPtr x.n < 2^w ∧ limit x.n < 2^w

theorem realizes : Realizes program entryRep (slice 23 enc) (fun x => parts (coeffRun x.A))
    (fun x => budget x.n) (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,fit,room⟩
  obtain ⟨t,run,_,out⟩ := program_spec (A := A) zero cells fit room
  exact ⟨_,run,out,trivial⟩

open MatrixAlgorithms.Elimination in
theorem time (n : ℕ) : budget n+1 = 16*n^4+85*n^3+257*n^2+372*n+300 := by
  have h := Sampling.time n
  unfold budget transferCost gridCost fillCost rowCost pairTime solveTime invTime queryTime
  ring_nf at h ⊢
  omega

theorem pc : program.size < 2^11 := by decide

open MatrixAlgorithms.Elimination in
theorem space (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    endPtr n < 2^w ∧ limit n < 2^w := by
  refine ⟨Sampling.room ((Nat.mul_le_mul_right _ (by decide : 10 ≤ 11)).trans hw),?_⟩
  have h := square_space (n := n) (w := w)
    ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 11)).trans hw)
  unfold limit pairBase base lastCell MatrixAlgorithms.Elimination.scratch
  ring_nf at h ⊢
  omega

theorem coefficients_work : UniformComputableInOLogWord input enc (fun x => parts (coeffRun x.A))
    Request.n (fun n => (n+1)^4) := by
  apply realizes.work (by decide) pc (by decide : 0 < 300)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,space hw⟩
  · intro x; rw [time]; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ t, ExecutesSlice w (program.program 23) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (enc.encode (parts (coeffRun A))) t ∧ t ≤ 16*n^4+85*n^3+257*n^2+372*n+300 := by
  rw [← time]
  exact realizes.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,space hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
