import Applications.Cut.Nonuniform.Batch.Price

/-! Standard uniform function theorem on the domain of Gram matrices.
The exact execution theorem also holds outside this domain whenever
the pivot digit limit holds. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


abbrev Instance := {a : Input // Gram a}
def gramEncoding : ValueEncoding Q Instance :=
  encoding.comap Subtype.val Subtype.val_injective

theorem work : UniformComputableInOLogWord gramEncoding Rational.vector
    (fun a => answer a.val) (fun a => size a.val) (fun u => (u+1)^6) := by
  have h : Realizes program (fun w (a : Instance) => entry w a.val) (slice 26 Rational.vector)
      (fun a => answer a.val) (fun a => budget a.val) (fun _ _ => True) :=
    fun w a => realizes w a.val
  apply h.work (by decide) pc (by decide : 0 < 2000)
  · intro a w hw _
    exact ⟨rfl,State.outputsSlice_initList _ _ rfl,room a.val hw⟩
  · exact fun a => bound a.property

theorem run (h : Gram a) (hw : Cslib.WordRAM.logWidth 11 (size a) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 26) (.initList (.inl 0) (encoding.encode a))
      (Rational.vector.encode (answer a)) t ∧ t ≤ budget a+1 ∧ t ≤ 2000*(size a+1)^6 := by
  have width : 11 ≤ w := (Nat.le_mul_of_pos_right 11 (Nat.succ_pos _)).trans hw
  obtain ⟨t,exec,le⟩ := execute a width (room a hw)
  exact ⟨t,exec,le,le.trans (bound h)⟩

end SC.BatchRAM
