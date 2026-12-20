import MatrixAlgorithms.VectorWork

/-! Sum an ordinary list of reals, including the empty list. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def total : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word 1))) Kernel.sum

theorem total_spec : Realizes total (entry vectorEnc) (scalarRegs 0 11) List.sum
    (fun l => 6*l.length+7) (Frame Set.univ ∅) := by
  rintro w l _ ⟨wide, fit, rfl⟩
  let s := initial (vectorEnc.encode l)
  have cells : OutputsSlice s.mem 0 (vectorEnc.encode l) := initial_slice (vectorEnc.encode l)
  have size := fit.1
  have encoded : vectorEnc.encode l = vectorEnc.encode (List.ofFn l.get) := by rw [List.ofFn_get]
  rw [encoded] at cells size
  rw [vector_length] at size
  obtain ⟨len, data⟩ := vector_slice.mp cells
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have one : 1 < 2^w := by omega
  have small : l.length < 2^w := by omega
  have head := exec_read (s := s) (addr := 0) (dst := 2) (v := .inl l.length) rfl len
    (Nat.two_pow_pos w) (decide_eq_true small)
  let d := ((s.set 2 (.inl l.length)).set 1 (.inl 1)).set 4 (.inl 1)
  obtain ⟨t, run, acc, keep, mem⟩ := Kernel.sum_spec (s := d) (p := 1) (x := l.get)
    ⟨rfl,rfl⟩ rfl small (by omega) data
  rw [← Fin.sum_ofFn, List.ofFn_get] at acc
  refine ⟨t, ?_, ⟨(keep 0 (by decide)).trans rfl, acc⟩, ⟨by simp, fun j _ => congrFun mem j⟩⟩
  exact (head.within.seq ((exec_word (dst := 1) one).within.seq
    ((exec_word (dst := 4) one).within.seq run))).mono (by dsimp; omega)

def totalProgram : Block := .seq total (.op (.store 0 11))

theorem total_time : Realizes totalProgram (entry vectorEnc) (slice 0 encReal) List.sum
    (fun l => 6*l.length+8) (Frame Set.univ {0}) := by
  simpa [totalProgram] using total_spec.compFrame (storeScalar 0 11)

theorem total_work : RealComputableInO (List.sum (α := ℝ)) (· + 1) List.length :=
  total_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init vectorEnc List.length) (fun _ => by omega)

end
end MatrixAlgorithms.Vector
