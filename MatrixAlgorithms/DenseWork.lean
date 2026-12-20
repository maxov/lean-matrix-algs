import MatrixAlgorithms.DenseInput

/-! A uniform implementation of Mathlib's matrix-vector product. The output starts
immediately after the last input cell, with its own length word. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def result (a : Input) := List.ofFn (a.A.mulVec a.x)

def locate : Block :=
  .seq Vector.header <| .seq (.op (.load 12 5)) <|
  .seq (.op (.alu .wordAdd 4 ![5,1])) <| .seq (.op (.alu .wordMul 6 ![12,5])) <|
  .seq (.op (.alu .wordAdd 14 ![4,6])) <| .seq (.op (.alu .wordAdd 6 ![14,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) (.op (.const 5 (.word 1)))

structure Located (a : Input) (s : D) : Prop extends Bounds s a.n where
  zero : s.regs 0 = .inl 0
  nr : s.regs 12 = .inl a.m
  left : s.regs 4 = .inl (a.n+3)
  right : s.regs 5 = .inl 1
  dest : s.regs 6 = .inl (size a+1)
  endPtr : s.regs 14 = .inl (size a)

theorem rows_le (a : Input) : a.m ≤ a.m * (a.n+1) :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The same prefix is useful when additional operands follow the matrix. -/
theorem locate_spec {w : ℕ} {s : D} (a : Input) (ptr : s.regs 0 = .inl 0)
    (len : s.mem 0 = .inl a.n) (rows : s.mem (a.n+1) = .inl a.m)
    (fit : size a+1 < 2^w) :
    ∃ t, Exec w locate s t 11 ∧ Located a t ∧ t.mem = s.mem := by
  have hm := rows_le a
  unfold size at fit
  have wide : a.n + 1 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have h := Vector.header_spec ptr len wide
  have r := exec_read (s := Vector.prepared s a.n) (addr := 5) (dst := 12) (v := .inl a.m)
    rfl (by exact rows) wide (decide_eq_true (show a.m < 2^w by omega))
  have first := exec_wordAdd (x := (Vector.prepared s a.n).set 12 (.inl a.m))
    (dst := 4) (a := 5) (b := 1) (u := a.n+1) (v := 1) rfl rfl (by omega : a.n+2 < 2^w)
  refine ⟨_, h.seq (r.seq (first.seq
    ((exec_wordMul (dst := 6) (a := 12) (b := 5) (i := a.m) (j := a.n+1)
      rfl rfl (by omega) wide (by omega)).seq
    ((exec_wordAdd (dst := 14) (a := 4) (b := 6) (u := a.n+2) (v := a.m*(a.n+1))
      rfl rfl (by omega)).seq
    ((exec_wordAdd (dst := 6) (a := 14) (b := 1) (u := size a) (v := 1) rfl rfl fit).seq
    ((exec_wordAdd (dst := 4) (a := 4) (b := 1) (u := a.n+2) (v := 1)
      rfl rfl (by omega)).seq (exec_word (dst := 5) one))))))), ?_, rfl⟩
  exact ⟨⟨rfl,rfl⟩, ptr, rfl, rfl, rfl, rfl, rfl⟩

def setup : Block := .seq locate (.op (.store 14 12))
def program : Block := .seq setup mv

structure Ready (w : ℕ) (a : Input) (s : D) : Prop extends Located a s where
  matrix : Rows s (a.n+3) a.A
  vec : Holds s 1 a.x
  head : s.mem (size a) = .inl a.m
  room : size a+1+a.m < 2^w

theorem setup_spec {w : ℕ} {a : Input} {d : D} (hs : withSpace enc w a d) :
    ∃ t, ExecWithin w setup d t 12 ∧ Ready w a t ∧ ∀ i ≠ size a, t.mem i = d.mem i := by
  obtain ⟨⟨_, _, rfl⟩, fit⟩ := hs
  rw [length] at fit
  obtain ⟨len, x, nr, mat⟩ := unpack (a := a) (initial_slice (enc.encode a))
  obtain ⟨s, run, reg, mem⟩ := locate_spec a rfl len nr (by omega : size a+1 < 2^w)
  have bound : a.m ≤ size a := by unfold size; have := rows_le a; omega
  have write := Exec.store (x := s) (addr := 14) (src := 12) (a := size a) (k := w)
    (by simp [real, model, address, reg.endPtr, show size a < 2^w by omega])
    (by simp [real, model, admissible, reg.nr, show a.m < 2^w by omega])
  refine ⟨_, (run.seq write).within, ⟨?_, ?_, ?_, ?_, by omega⟩, ?_⟩
  · exact ⟨⟨reg.one, reg.len⟩, reg.zero, reg.nr, reg.left, reg.right, reg.dest, reg.endPtr⟩
  · intro i j
    have h := Nat.mul_le_mul_right (a.n+1) i.isLt
    rw [Nat.succ_mul] at h
    have ne : a.n+3+i.val*(a.n+1)+j.val ≠ size a := by unfold size; omega
    exact (Function.update_of_ne ne _ _).trans ((congrFun mem _).trans (mat i j))
  · intro j
    have ne : 1+j.val ≠ size a := by unfold size; omega
    exact (Function.update_of_ne ne _ _).trans ((congrFun mem _).trans (x j))
  · simp [Data.write, reg.nr]
  · exact fun i hi => (Function.update_of_ne hi _ _).trans (congrFun mem i)

theorem mv_time : Realizes program (withSpace enc) (slice 14 vectorEnc) result
    (fun a => 12 + (1 + (a.m * (9*a.n+11) + 2)))
    (fun s t => ∃ a : Input, OutputsSlice s.mem 0 (enc.encode a) ∧
      ∀ i < size a, t.mem i = s.mem i) := by
  intro w a s hs
  obtain ⟨d, setupRun, h, frame⟩ := setup_spec hs
  obtain ⟨t, run, _, data, keep, rest⟩ := mv_spec h.toBounds h.nr h.left h.right h.dest
    (by unfold size; omega) (by unfold size; omega) h.room h.matrix h.vec
  have ptr := (keep 14 (by decide)).trans h.endPtr
  refine ⟨t, setupRun.seq run, vector_result ptr (by have := h.room; omega)
    ((rest _ (by omega)).trans h.head) data, a, ?_, ?_⟩
  · rw [hs.1.2.2]; exact initial_slice _
  · intro i hi
    exact (rest i (by omega)).trans (frame i hi.ne)

/-- The output is a readable length-prefixed vector. This includes the halt. -/
theorem mv_run (a : Input) {w : ℕ} (wide : 8 ≤ w) (fit : InputFits w (enc.encode a))
    (room : 2 * size a + 2 < 2^w) :
    ∃ n, ExecutesSlice (M := real) w (program.program 14)
      (.initList (.inl 0) (enc.encode a)) (vectorEnc.encode (result a)) n ∧
      n ≤ a.m * (9*a.n+11) + 16 := by
  have pc : program.size < 2^w := lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨n, run, bound⟩ := mv_time.executesSlice (w := w) (a := a) (s := initial (enc.encode a))
    ⟨⟨wide, fit, rfl⟩, by rw [length]; exact room⟩ pc
  exact ⟨n, run, by omega⟩

theorem mv_work : RealComputableInO result (· + 1) size := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 12)
    (program.program 14) (by decide) (by decide)
  intro a w hw fit
  obtain ⟨wide, room⟩ := space_of_width hw
  obtain ⟨n, run, bound⟩ := mv_run a wide fit (by omega)
  refine ⟨n, run, ?_⟩
  unfold size
  rw [show a.m*(9*a.n+11) = 9*(a.m*a.n) + 11*a.m by ring] at bound
  rw [Nat.mul_add a.m, Nat.mul_one]
  omega

end
end MatrixAlgorithms.Dense
