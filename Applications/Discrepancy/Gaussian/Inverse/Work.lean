import Applications.Discrepancy.Gaussian.Inverse.Start

/-! Invert the input in place, including the singular and empty
cases. The returned slice has exactly the original shape. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def program : Prog := .seq init calculate
def start : Rep Q 48 Request := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧ limit a.n < 2^w

def answer (a : Request) : Request := ⟨a.n,inverse a.A⟩

theorem realizes : Realizes program start (slice 30 input) answer (fun a => 13+cost a.n)
    (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,fit⟩
  obtain ⟨a,go,h,mem⟩ := init_spec (A := A) zero cells fit
  have src : work n < 2^w := by change limit n < 2^w at fit; unfold limit dest at fit; omega
  have mat := (data cells src).2
  obtain ⟨t,run,z,out,k⟩ := calculate_spec h (mat.keep mem) fit
  obtain ⟨dim,re,im⟩ := lengths cells
  refine ⟨_,(go.seq run).within,result z out ?_ ?_ ?_,trivial⟩
  · rw [k 0 (by omega),mem,dim]
  · rw [k 1 (by omega),mem,re]
  · rw [k _ (Or.inr rfl),mem,im]

theorem time (n : ℕ) : 13+cost n+1 = 384*n^3+204*n^2+46*n+46 := by
  unfold cost fillTime square putTime MatrixAlgorithms.Elimination.invTime
  ring

theorem pc : program.size < 2^10 := by decide

theorem room (hw : Cslib.WordRAM.logWidth 10 n ≤ w) : limit n < 2^w := by
  have h := MatrixAlgorithms.Elimination.square_space (n := n) (w := w)
    ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 10)).trans hw)
  unfold limit dest square work imag MatrixAlgorithms.Elimination.scratch
  ring_nf at h ⊢
  omega

theorem inverse_work : UniformComputableInOLogWord input input answer
    Request.n (fun n => (n+1)^3) := by
  apply realizes.work (by decide) pc (by decide : 0 < 384)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
  · intro x; rw [time]; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 10 n ≤ w) :
    ∃ t, ExecutesSlice w (program.program 30) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (input.encode ⟨n,inverse A⟩) t ∧ t ≤ 384*n^3+204*n^2+46*n+46 := by
  rw [← time]
  exact realizes.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double
