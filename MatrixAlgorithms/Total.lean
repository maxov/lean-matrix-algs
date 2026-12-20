import MatrixAlgorithms.VectorWork

/-! Common setup and output for a scalar reduction over one vector. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def reduction (kernel : Block) : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word 1))) kernel

def scalarProgram (kernel : Block) : Block := .seq (reduction kernel) (.op (.store 0 11))

theorem reduction_time {α : Type} {enc : ValueEncoding real α} {kernel : Block}
    {value : α → ℝ} {cost : α → ℕ} (n : α → ℕ) (x : (a : α) → Vec (n a))
    (encoded : ∀ a, enc.encode a = vectorEnc.encode (List.ofFn (x a)))
    (compute : ∀ a w (s : D), Bounds s (n a) → s.regs 4 = .inl 1 →
      n a < 2^w → 1+n a ≤ 2^w → Holds s 1 (x a) →
      ∃ t, ExecWithin w kernel s t (cost a) ∧ t.regs 11 = .inr (value a) ∧
        Keep s t ∧ t.mem = s.mem) :
    Realizes (scalarProgram kernel) (entry enc) (slice 0 encReal) value
      (fun a => cost a+4) (Frame Set.univ {0}) := by
  have block : Realizes (reduction kernel) (entry enc) (scalarRegs 0 11) value
      (fun a => cost a+3) (Frame Set.univ ∅) := by
    rintro w a _ ⟨wide, fit, rfl⟩
    let s := initial (enc.encode a)
    have cells : OutputsSlice s.mem 0 (enc.encode a) := initial_slice _
    have size := fit.1
    rw [encoded] at cells size
    rw [vector_length] at size
    obtain ⟨len, data⟩ := vector_slice.mp cells
    have room := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    have one : 1 < 2^w := by omega
    have small : n a < 2^w := by omega
    have head := exec_read (s := s) (addr := 0) (dst := 2) (v := .inl (n a)) rfl len
      (Nat.two_pow_pos w) (decide_eq_true small)
    let d := ((s.set 2 (.inl (n a))).set 1 (.inl 1)).set 4 (.inl 1)
    obtain ⟨t, run, acc, keep, mem⟩ := compute a w d ⟨rfl,rfl⟩ rfl small (by omega) data
    refine ⟨t, ?_, ⟨(keep 0 (by decide)).trans rfl, acc⟩, ⟨by simp, fun j _ => congrFun mem j⟩⟩
    exact (head.within.seq ((exec_word (dst := 1) one).within.seq
      ((exec_word (dst := 4) one).within.seq run))).mono (by dsimp; omega)
  simpa [scalarProgram] using block.compFrame (storeScalar 0 11)

def totalProgram : Block := scalarProgram Kernel.sum

theorem total_time : Realizes totalProgram (entry vectorEnc) (slice 0 encReal) List.sum
    (fun l => 6*l.length+8) (Frame Set.univ {0}) := by
  apply reduction_time (cost := fun l => 6*l.length+4) List.length List.get (by simp)
  intro l w s head base fit room data
  obtain ⟨t, run, acc, keep, mem⟩ := Kernel.sum_spec head base fit room data
  rw [← Fin.sum_ofFn, List.ofFn_get] at acc
  exact ⟨t,run.mono (by omega),acc,keep,mem⟩

theorem total_work : RealComputableInO (List.sum (α := ℝ)) (· + 1) List.length :=
  total_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init vectorEnc List.length) (fun _ => by omega)

end
end MatrixAlgorithms.Vector
