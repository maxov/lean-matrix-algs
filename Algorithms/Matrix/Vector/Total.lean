import Algorithms.Matrix.Vector.Arithmetic

/-! Common setup for a single vector and scalar output for reductions. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def singleSetup : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) (.op (.const 4 (.word 1)))

theorem single_spec {n w : ℕ} {s : D} {x : Vec n} (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn x)))
    (wide : 8 ≤ w) (size : n+1 ≤ 2^w) :
    ∃ d, Exec w singleSetup s d 3 ∧ Bounds d n ∧ d.regs 4 = .inl 1 ∧
      d.regs 0 = .inl 0 ∧ Holds d 1 x ∧ d.mem = s.mem := by
  obtain ⟨len,data⟩ := vector_slice.mp cells
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  have one : 1 < 2^w := by omega
  have head := exec_read (dst := 2) zero len (Nat.two_pow_pos w)
    (decide_eq_true (show n < 2^w by omega))
  exact ⟨_, head.seq ((exec_word (dst := 1) one).seq (exec_word (dst := 4) one)),
    ⟨rfl,rfl⟩,rfl,zero,data,rfl⟩

def scalarProgram (acc : Reg) (kernel : Block) : Block :=
  .seq (.seq singleSetup kernel) (.op (.store 0 acc))

theorem reduction_time (acc : Reg) {α : Type} {enc : ValueEncoding real α} {kernel : Block}
    {value : α → ℝ} {cost : α → ℕ} (n : α → ℕ) (x : (a : α) → Vec (n a))
    (encoded : ∀ a, enc.encode a = vectorEnc.encode (List.ofFn (x a)))
    (compute : ∀ a w (s : D), Bounds s (n a) → s.regs 4 = .inl 1 →
      n a < 2^w → 1+n a ≤ 2^w → Holds s 1 (x a) →
      ∃ t, ExecWithin w kernel s t (cost a) ∧ t.regs acc = .inr (value a) ∧
        Keep s t ∧ t.mem = s.mem) :
    Realizes (scalarProgram acc kernel) (entry enc) (slice 0 encReal) value
      (fun a => cost a+4) (Frame Set.univ {0}) := by
  have block : Realizes (.seq singleSetup kernel) (entry enc) (scalarRegs 0 acc) value
      (fun a => cost a+3) (Frame Set.univ ∅) := by
    rintro w a _ ⟨wide, fit, rfl⟩
    let s := initial (enc.encode a)
    have cells : OutputsSlice s.mem 0 (enc.encode a) := initial_slice _
    have size := fit.1
    rw [encoded] at cells size
    rw [vector_length] at size
    obtain ⟨d,setup,header,base,zero,data,same⟩ := single_spec rfl cells wide size
    obtain ⟨t,run,acc,keep,mem⟩ := compute a w d header base (by omega) (by omega) data
    exact ⟨t,(setup.within.seq run).mono (by dsimp; omega),
      ⟨(keep 0 (by decide)).trans zero,acc⟩,⟨by simp,fun j _ => congrFun (mem.trans same) j⟩⟩
  simpa [scalarProgram] using block.compFrame (storeScalar 0 acc)

def totalProgram : Block := scalarProgram 11 Kernel.sum

theorem total_time : Realizes totalProgram (entry vectorEnc) (slice 0 encReal) List.sum
    (fun l => 6*l.length+8) (Frame Set.univ {0}) := by
  apply reduction_time 11 (cost := fun l => 6*l.length+4) List.length List.get (by simp)
  intro l w s head base fit room data
  obtain ⟨t, run, acc, keep, mem⟩ := Kernel.sum_spec head base fit room data
  rw [← Fin.sum_ofFn, List.ofFn_get] at acc
  exact ⟨t,run.mono (by omega),acc,keep,mem⟩

theorem total_work : RealComputableInO (List.sum (α := ℝ)) (· + 1) List.length :=
  total_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init vectorEnc List.length) (fun _ => by omega)

end
end MatrixAlgorithms.Vector
