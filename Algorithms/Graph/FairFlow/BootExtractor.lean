import Algorithms.Graph.Congestion.EngineCall
import Algorithms.Matrix.Sparse.FromAddresses

/-! Give the extraction engine registers 2 through 12. The virtual
input pointer is the first word of the local spill area. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {s : D} {p logAt k w : ℕ}

def forestRegs : Fin 11 ↪ Fin 24 := ⟨fun i => ⟨2+i.val,by omega⟩,
  fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def bootForest (p logAt k : ℕ) : Block :=
  .seq (.op (.const 2 (.word p))) <| .seq (.op (.const 3 (.word (p+65)))) <|
  .seq (.op (.const 8 (.word logAt))) <| .seq (.op (.const 9 (.word 1))) <|
  .seq (.op (.const 10 (.word logAt))) <| .seq (.op (.const 11 (.word k))) (storeAt 0 2 2 0)

theorem bootForest_spec (zero : s.regs 0 = .inl 0)
    (low : p+65 < 2^w) (hi : logAt < 2^w) (len : k < 2^w) :
    ∃ t, ExecWithin w (bootForest p logAt k) s t 8 ∧
      t.regs (forestRegs 0) = .inl p ∧ t.regs (forestRegs 1) = .inl (p+65) ∧
      t.regs (forestRegs 6) = .inl logAt ∧ t.regs (forestRegs 7) = .inl 1 ∧
      t.regs (forestRegs 8) = .inl logAt ∧ t.regs (forestRegs 9) = .inl k ∧
      t.mem p = .inl 0 ∧ ∀ i, i ≠ p → t.mem i = s.mem i := by
  let u := ((((((s.set 2 (.inl p)).set 3 (.inl (p+65))).set 8 (.inl logAt)).set 9
    (.inl 1)).set 10 (.inl logAt)).set 11 (.inl k))
  have start : Exec w (bootForest p logAt k) s ((u.set 2 (.inl p)).write p (.inl 0)) 8 := by
    unfold bootForest
    exact thenDo 7 (exec_word (by omega : p < 2^w)) <| thenDo 6 (exec_word low) <|
      thenDo 5 (exec_word hi) <| thenDo 4 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 3 (exec_word hi) <| thenDo 2 (exec_word len) <|
      exec_storeWordAt (a := p) (i := 0) rfl zero (by omega) (by decide) zero (by omega)
  exact ⟨_,start.within,rfl,rfl,rfl,rfl,rfl,rfl,by simp [Data.write],
    fun i h => by simp [Data.write,Function.update_of_ne h,Data.set,u]⟩

end GraphAlgorithms.Congestion.Network.Regional
