import Applications.Discrepancy.Projection.Basis.Input

/-! Frontier function complexity of row selection. This includes
testing dependent rows, the writes for both outputs and final halt. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def size (n d : ℕ) := n*(n+1)^2*(n+d+1)+d

theorem time (n d : ℕ) : budget n d+1 =
    28+n*(48*n^3+27*n^2+23*n+20*n^2*d+11*n*d+7*d+59) := by
  unfold budget loopCost attemptCost rankTime formTime Elimination.invTime
  ring

theorem bound (n d : ℕ) : budget n d+1 ≤ 59*(size n d+1) := by
  rw [time,size]
  ring_nf
  omega

theorem room (hw : Cslib.WordRAM.logWidth 9 (size n d) ≤ w) :
    Layout w 3 (base n d) n d := by
  have hw' : Cslib.WordRAM.logWidth 8 (size n d) ≤ w :=
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)).trans hw
  have h := (space_of_width hw').2
  refine ⟨le_rfl,?_,?_,?_⟩
  all_goals
    simp only [free,workBase,base,start,gramSpace,Elimination.scratch,size] at *
    ring_nf at h ⊢
    omega

theorem pc : program.size < 2^9 := by decide

theorem work : UniformComputableInOLogWord (tableEnc ℚ) encoding (fun a => result a.A)
    (fun a => size a.m a.n) (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 59)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
  · exact fun _ => bound _ _

theorem execute (J : Matrix (Fin n) (Fin d) ℚ)
    (hw : Cslib.WordRAM.logWidth 9 (size n d) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 24)
      (.initList (.inl 0) ((tableEnc ℚ).encode ⟨n,d,J⟩))
      (encoding.encode (result J)) t ∧ t ≤ budget n d+1 :=
  realizes.executesSlice (a := ⟨n,d,J⟩)
    (s := (State.initList (M := Q) (.inl 0) ((tableEnc ℚ).encode ⟨n,d,J⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
