import Algorithms.Laplacian.Execution.Setup.Tolerances

/-! Compute the split count, confidence exponent and row capacity. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

theorem Room.capacity (h : Room n m w δ η ε) :
    (m+n)*copies n δ η + 1 < 2^w := by
  refine lt_of_le_of_lt ?_ ((radix_lower _ _).trans_lt h.radix)
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem Room.graph (h : Room n m w δ η ε) (he : 0 < η) :
    2^Nat.clog 2 n < 2^w := by
  have msize : n ≤ (m+n)*copies n δ η+1 :=
    (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_right _ (pos n δ he)).trans (Nat.le_succ _))
  apply lt_of_le_of_lt _ h.radix
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.clog_monotone 2 msize
  unfold bits digits
  omega

def levelCode : Block :=
  .seq (.op (.alu .wordMul 16 ![11,14])) <| .seq (.op (.const 17 (.word 3))) <|
  .seq (.op (.alu .wordAdd 16 ![17,16])) <| .seq (.op (.alu .wordAdd 17 ![1,14]))
    (.op (.alu .wordAdd 17 ![17,16]))

theorem level_spec (room : Room n m w δ η ε) (he : 0 < η)
    (one : s.regs 1 = .inl 1) (a : s.regs 11 = .inl ⌈δ⌉₊) (l : s.regs 14 = .inl (Nat.clog 2 n)) :
    ∃ t, Exec w levelCode s t 5 ∧ t.regs 16 = .inl (exponent n δ) ∧
      t.regs 17 = .inl (levels n (confidence n δ)) ∧ Frame {16,17} ∅ s t := by
  have b := Nat.lt_two_pow_self.trans room.radix
  have le : Nat.clog 2 n ≤ Nat.clog 2 ((m+n)*copies n δ η + 1) :=
    Nat.clog_monotone _ ((Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_right _ (pos n δ he)).trans (Nat.le_succ _)))
  unfold bits digits exponent at b
  rw [levels_eq]
  refine ⟨_,thenDo 4 (exec_wordMul a l room.d (by omega) (by omega)) <|
    thenDo 3 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 2 (exec_wordAdd (u := 3) (v := ⌈δ⌉₊ * Nat.clog 2 n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 1) (v := Nat.clog 2 n) (by exact one) (by exact l) (by omega))
      (exec_wordAdd (u := 1+Nat.clog 2 n) (v := exponent n δ) rfl rfl (by unfold exponent; omega)),
      rfl,rfl,⟨?_,fun _ _ => rfl⟩⟩
  intro i hi
  simp at hi
  simp [Data.set,hi.1,hi.2]

def capacityCode : Block :=
  .seq (.op (.alu .wordMul 18 ![12,12])) <| .seq (.op (.const 19 (.word 256))) <|
  .seq (.op (.alu .wordMul 18 ![19,18])) <| .seq (.op (.alu .wordMul 19 ![17,17])) <|
  .seq (.op (.alu .wordMul 18 ![18,19])) <| .seq (.op (.alu .wordAdd 19 ![2,3])) <|
  .seq (.op (.alu .wordMul 19 ![19,18])) (.op (.alu .wordAdd 19 ![19,1]))

theorem capacity_spec (room : Room n m w δ η ε) (hn : 1 < n) (he : 0 < η)
    (h : Header n m s) (c : s.regs 12 = .inl ⌈η⁻¹⌉₊)
    (l : s.regs 17 = .inl (levels n (confidence n δ))) :
    ∃ t, Exec w capacityCode s t 8 ∧ t.regs 18 = .inl (copies n δ η) ∧
      t.regs 19 = .inl ((m+n)*copies n δ η+1) ∧ Frame {18,19} ∅ s t := by
  let C := ⌈η⁻¹⌉₊
  let L := levels n (confidence n δ)
  have eq : copies n δ η = 256*(C*C)*(L*L) := by rw [copies,copiesFor,pow_two,pow_two]
  have cp : 0 < C := Nat.ceil_pos.mpr (by positivity)
  have lp : 0 < L := levels_pos _ _
  have cap := room.capacity
  have r : copies n δ η < 2^w := (Nat.le_mul_of_pos_left _ (by omega : 0 < m+n)).trans_lt (by omega)
  have ll : L*L < 2^w := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 256*(C*C))).trans_lt
    (eq ▸ r)
  have lf := (Nat.le_mul_of_pos_right _ lp).trans_lt ll
  have cc : 256*(C*C) < 2^w := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L*L)).trans_lt
    (eq ▸ r)
  have mn := (Nat.le_mul_of_pos_right (m+n) (pos n δ he)).trans_lt (by omega : (m+n)*copies n δ η < 2^w)
  rw [eq]
  have big := room.fixed
  refine ⟨_,thenDo 7 (exec_wordMul c c room.c room.c (by change C*C < _; omega)) <|
    thenDo 6 (exec_word (by omega : 256 < 2^w)) <|
    thenDo 5 (exec_wordMul (i := 256) (j := C*C) rfl rfl (by omega) (by omega) cc) <|
    thenDo 4 (exec_wordMul (i := L) (j := L) (by exact l) (by exact l) lf lf ll) <|
    thenDo 3 (exec_wordMul (i := 256*(C*C)) (j := L*L) rfl rfl cc ll (eq ▸ r)) <|
    thenDo 2 (exec_wordAdd (u := m) (v := n) (by exact h.edges) (by exact h.vertices) mn) <|
    thenDo 1 (exec_wordMul (i := m+n) (j := 256*(C*C)*(L*L)) rfl rfl mn (eq ▸ r)
      (by rw [← eq]; omega))
      (exec_wordAdd (u := (m+n)*(256*(C*C)*(L*L))) (v := 1) rfl (by exact h.one) (eq ▸ cap)),
      rfl,rfl,⟨?_,fun _ _ => rfl⟩⟩
  intro i hi
  simp at hi
  simp [Data.set,hi.1,hi.2]

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
