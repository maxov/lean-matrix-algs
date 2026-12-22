import Algorithms.Graph.FairFlow.RestrictRows
import Algorithms.Graph.FairFlow.RegionalInput
import Algorithms.Matrix.Indexed.AnchorLevel

/-! Pack the restricted labels into the owner table. The source
has index n+1 among n leaves followed by the three hubs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def beginOwners : Block :=
  .seq (.op (.alu .wordAdd 15 ![2,1])) <| .seq (.op (.const 8 (.word 3))) <|
  .seq (.op (.alu .wordAdd 2 ![2,8])) <| .seq (.op (.alu .wordMul 14 ![18,2])) <|
  .seq (.op (.alu .wordAdd 14 ![14,1])) <| .seq (.op (.copy 4 17)) <|
  .seq (.op (.copy 5 16)) <| .seq (.op (.copy 6 1)) <|
  .seq (.op (.copy 7 17)) (.op (.copy 12 18))

theorem beginOwners_spec {n k : ℕ} (head : Bounds s n) (zero : s.regs 0 = .inl 0)
    (src : s.regs 16 = .inl q) (dst : s.regs 17 = .inl p) (len : s.regs 18 = .inl k)
    (sep : q+k*(n+3) ≤ p) (room : p+(k+1)*(n+4) < 2^w) :
    ∃ d, Exec w beginOwners s d 10 ∧ Levels.Cursor (n+3) 1 p q p k d ∧
      d.regs 14 = .inl (k*(n+3)+1) ∧ d.regs 15 = .inl (n+1) ∧ d.mem = s.mem := by
  rw [Nat.succ_mul,Nat.mul_add] at room
  rw [Nat.mul_add] at sep
  unfold beginOwners
  refine ⟨_,thenDo 9 (exec_wordAdd head.len head.one (by omega : n+1 < 2^w)) <|
    thenDo 8 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 7 (exec_wordAdd (u := n) (v := 3) (by exact head.len) rfl (by omega)) <|
    thenDo 6 (exec_wordMul (i := k) (j := n+3) (by exact len) rfl (by omega) (by omega)
      (by rw [Nat.mul_add]; omega)) <|
    thenDo 5 (exec_wordAdd (u := k*(n+3)) (v := 1) rfl (by exact head.one)
      (by rw [Nat.mul_add]; omega)) <|
    thenDo 4 (exec_copy (n := p) (by exact dst) (by omega)) <|
    thenDo 3 (exec_copy (n := q) (by exact src) (by omega)) <|
    thenDo 2 (exec_copy (n := 1) (by exact head.one) (by omega)) <|
    thenDo 1 (exec_copy (n := p) (by exact dst) (by omega))
      (exec_copy (n := k) (by exact len) (by omega)),
    ⟨⟨head.one,rfl⟩,zero,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def anchorRows : Block := .seq beginOwners Levels.anchored

theorem anchorRows_spec (head : Bounds s U.card) (zero : s.regs 0 = .inl 0)
    (src : s.regs 16 = .inl q) (dst : s.regs 17 = .inl p) (len : s.regs 18 = .inl (ps.length+1))
    (sep : q+(ps.length+1)*(U.card+3) ≤ p) (room : p+(ps.length+2)*(U.card+4) < 2^w)
    (data : OutputsSlice s.mem q ((regionalRows U ps).flatMap Levels.words)) :
    ∃ t, ExecWithin w anchorRows s t ((ps.length+1)*((U.card+3)*8+12)+(U.card+3)*6+21) ∧
      OutputsSlice t.mem p (ownerRows U ps) ∧ Outside s t p ((ps.length+2)*(U.card+4)) := by
  obtain ⟨d,go,cur,val,idx,mem⟩ := beginOwners_spec head zero src dst len sep room
  obtain ⟨t,put,out,rest⟩ := Levels.anchored_spec (w := w) (p := p) (q := q) (s := d)
    (regionalRows U ps) (by rw [rowCount,retained_card]; exact cur)
    (by rw [rowCount,retained_card]; exact val) idx (by rw [retained_card]; omega)
    (by rw [rowCount,retained_card]; exact room) (by rw [rowCount,retained_card]; exact sep)
    (by rw [mem]; exact data)
  rw [rowCount,retained_card] at put rest
  rw [rowCount] at out
  rw (occs := .pos [1]) [retained_card] at out
  exact ⟨t,(go.within.seq put).mono (by omega),out,fun j hj => (rest j hj).trans (congrFun mem _)⟩

end GraphAlgorithms.Congestion.Network.Regional
