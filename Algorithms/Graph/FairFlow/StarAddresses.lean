import Algorithms.Graph.FairFlow.EmitStars

/-! Game columns are in root, source, sink order. Trimming stores
the root last. Both layouts feed the same three writers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n j z : ℕ} {s : D}

def positions (trim : Bool) := if trim then trimAddress else gameAddress

def starAddresses (trim : Bool) : Block :=
  let setup : Block := .seq (.op (.copy 7 23)) (.op (.copy 9 14))
  let columns : Block := if trim then
    .seq (.op (.copy 17 15)) <| .seq (.op (.alu .wordAdd 23 ![15,7]))
      (.op (.alu .wordAdd 16 ![23,7]))
  else
    .seq (.op (.copy 16 15)) <| .seq (.op (.alu .wordAdd 17 ![15,7]))
      (.op (.alu .wordAdd 23 ![17,7]))
  .seq setup columns

theorem starAddresses_spec (trim : Bool)
    (len : s.regs 23 = .inl n) (keys : s.regs 14 = .inl j) (first : s.regs 15 = .inl z)
    (fit : j < 2^w) (bound : z+3*n < 2^w) :
    ∃ t, Exec w (starAddresses trim) s t 5 ∧ t.mem = s.mem ∧
      t.regs 7 = .inl n ∧ t.regs 9 = .inl j ∧
      ∀ i, t.regs (pointer i) = .inl (positions trim z n i) := by
  cases trim <;> simp only [starAddresses,Bool.false_eq_true,ite_false,ite_true] <;>
    refine ⟨_,(thenDo 1 (exec_copy len (by omega)) (exec_copy (n := j) (by exact keys) fit)).seq
      (thenDo 2 (exec_copy (n := z) (by exact first) (by omega)) <|
       thenDo 1 (exec_wordAdd (u := z) (v := n) (by exact first) rfl (by omega))
        (exec_wordAdd (u := z+n) (v := n) rfl rfl (by omega))),rfl,rfl,rfl,?_⟩
  all_goals
    rintro (_|(_|_)) <;> simp [positions,pointer,trimAddress,gameAddress,spokeIndex,hubIndex,
      Data.set,two_mul,add_assoc]

theorem positions_le (trim : Bool) (z n : ℕ) (i : Option Bool) :
    positions trim z n i+n ≤ z+3*n := by
  cases trim <;> rcases i with _|(_|_) <;>
    simp [positions,trimAddress,gameAddress,spokeIndex,hubIndex] <;> omega

end GraphAlgorithms.Congestion.Network.Regional
