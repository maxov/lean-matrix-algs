import Algorithms.Graph.FairFlow.LocateLevel

/-! The draw number is (level + 1) times the full depth minus
the remaining depth. The stride includes every round and vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b

def drawAddress : Block :=
  .seq (.op (.alu .wordMul 20 ![5,10])) <| .seq (.op (.alu .wordSub 20 ![20,15])) <|
  .seq (.op (.alu .wordMul 20 ![20,12])) <| .seq (.op (.alu .wordAdd 20 ![9,20]))
    (.op (.alu .wordDiv 21 ![12,3]))

theorem drawAddress_spec {i d : ℕ} (pos : 0 < n) (cur : i < b)
    (left : 0 < d) (remains : d ≤ depth b)
    (sz : s.regs 3 = .inl n) (level : s.regs 5 = .inl (i+1))
    (ptr : s.regs 9 = .inl q) (dep : s.regs 10 = .inl (depth b))
    (width : s.regs 12 = .inl (gameRounds b K*n)) (count : s.regs 15 = .inl d)
    (room : q+signCount b n < 2^w) :
    ∃ t, Exec w drawAddress s t 5 ∧ t.regs 20 = .inl (drawBase q b n i (depth b-d)) ∧
      t.regs 21 = .inl (gameRounds b K) ∧ t.mem = s.mem := by
  let W := gameRounds b K*n
  let j := (i+1)*depth b
  have bp : 0 < b := by omega
  have rounds := gameRounds_ge bp K
  have wide : n ≤ W := Nat.le_mul_of_pos_left _ (by omega)
  have prod : (i+1)*depth b ≤ b*depth b := Nat.mul_le_mul_right _ cur
  have lim : j*W ≤ signCount b n := by
    rw [signCount,← Nat.mul_assoc b]
    exact Nat.mul_le_mul_right _ prod
  have dl : depth b ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  have il : i+1 ≤ j := Nat.le_mul_of_pos_right _ (by omega)
  have jl : j ≤ j*W := Nat.le_mul_of_pos_right _ (by omega)
  have wl : W ≤ j*W := Nat.le_mul_of_pos_left _ (by omega)
  have step := Nat.mul_le_mul_right W (Nat.sub_le j d)
  have eq : j-d = i*depth b+(depth b-d) := by unfold j; rw [Nat.succ_mul]; omega
  unfold drawAddress
  refine ⟨_,thenDo 4 (exec_wordMul level dep (by omega) (by omega) (by change j < _; omega)) <|
    thenDo 3 (exec_wordSub (i := j) (j := d) rfl (by exact count) (by omega) (by omega)) <|
    thenDo 2 (exec_wordMul (i := j-d) (j := W) rfl (by exact width) (by omega) (by omega) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := q) (v := (j-d)*W) (by exact ptr) rfl (by omega))
      (exec_wordDiv (i := W) (j := n) (by exact width) (by exact sz) (by omega) (by omega) pos),
    ?_,congrArg Sum.inl (Nat.mul_div_cancel _ pos),rfl⟩
  unfold drawBase
  rw [← eq]
  rfl

end GraphAlgorithms.Congestion.Network.Traversal
