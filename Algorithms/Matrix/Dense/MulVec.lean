import Algorithms.Matrix.Dense.Layout

/-! A uniform implementation of Mathlib's matrix-vector product. The output starts
immediately after the last input cell, with its own length word. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def setup : Block := .seq locate (.op (.store 14 12))
def program : Block := .seq setup mv

structure Ready (w : ℕ) (a : Input) (s : D) : Prop extends Located a s where
  matrix : Rows s (a.n+3) a.A
  vec : Holds s 1 a.x
  head : s.mem (size a) = .inl a.m
  room : size a+1+a.m < 2^w

private theorem setup_live {w : ℕ} {d : D} (a : Input) (zero : d.regs 0 = .inl 0)
    (input : OutputsSlice d.mem 0 (enc.encode a)) (fit : size a + 1 + a.m < 2^w) :
    ∃ t, ExecWithin w setup d t 12 ∧ Ready w a t ∧ ∀ i ≠ size a, t.mem i = d.mem i := by
  obtain ⟨len, x, nr, mat⟩ := unpack (a := a) input
  obtain ⟨s, run, reg, mem⟩ := locate_spec a zero len nr (by omega : size a+1 < 2^w)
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

theorem setup_spec {w : ℕ} {a : Input} {d : D} (hs : withSpace enc w a d) :
    ∃ t, ExecWithin w setup d t 12 ∧ Ready w a t ∧ ∀ i ≠ size a, t.mem i = d.mem i := by
  obtain ⟨⟨_, _, rfl⟩, fit⟩ := hs
  rw [length] at fit
  have bound : a.m ≤ size a := by unfold size; have := rows_le a; omega
  exact setup_live a rfl (initial_slice _) (by omega)

/-- Call on an encoded prefix. The output follows the input and the
frame covers the prefix and any live cells beyond the result. -/
theorem mulVec_call {w : ℕ} {s : D} (a : Input) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (enc.encode a)) (fit : size a + 1 + a.m < 2^w) :
    ∃ t, ExecWithin w program s t (12 + (1 + (a.m * (9*a.n+11) + 2))) ∧
      slice 14 vectorEnc w (mulVec a) t ∧ Outside s t (size a) (a.m+1) := by
  obtain ⟨d, setupRun, h, frame⟩ := setup_live a zero input fit
  obtain ⟨t, run, _, data, keep, rest⟩ := mv_spec h.toBounds h.nr h.left h.right h.dest
    (by unfold size; omega) (by unfold size; omega) h.room h.matrix h.vec
  have ptr := (keep 14 (by decide)).trans h.endPtr
  refine ⟨t, setupRun.seq run, vector_result ptr (by have := h.room; omega)
    ((rest _ (by omega)).trans h.head) data, ?_⟩
  intro i hi
  exact (rest i (by omega)).trans (frame i (by omega))

theorem mulVec_time : Realizes program (withSpace enc) (slice 14 vectorEnc) result
    (fun a => 12 + (1 + (a.m * (9*a.n+11) + 2)))
    (fun s t => ∃ a : Input, OutputsSlice s.mem 0 (enc.encode a) ∧
      ∀ i < size a, t.mem i = s.mem i) := by
  rintro w a _ ⟨⟨_,_,rfl⟩, room⟩
  rw [length] at room
  have bound : a.m ≤ size a := by unfold size; have := rows_le a; omega
  obtain ⟨t,run,out,frame⟩ := mulVec_call (w := w) (s := initial (enc.encode a)) a rfl
    (initial_slice _) (by omega)
  exact ⟨t,run,out,a,initial_slice _,fun i hi => frame i (by omega)⟩

/-- The output is a readable length-prefixed vector. This includes the halt. -/
theorem mulVec_run (a : Input) {w : ℕ} (wide : 8 ≤ w) (fit : InputFits w (enc.encode a))
    (room : 2 * size a + 2 < 2^w) :
    ∃ n, ExecutesSlice (M := real) w (program.program 14)
      (.initList (.inl 0) (enc.encode a)) (vectorEnc.encode (result a)) n ∧
      n ≤ a.m * (9*a.n+11) + 16 := by
  have pc : program.size < 2^w := lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨n, run, bound⟩ := mulVec_time.executesSlice (w := w) (a := a) (s := initial (enc.encode a))
    ⟨⟨wide, fit, rfl⟩, by rw [length]; exact room⟩ pc
  exact ⟨n, run, by omega⟩

theorem mulVec_work : RealComputableInO result (· + 1) size := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 12)
    (program.program 14) (by decide) (by decide)
  intro a w hw fit
  obtain ⟨wide, room⟩ := space_of_width hw
  obtain ⟨n, run, bound⟩ := mulVec_run a wide fit (by omega)
  refine ⟨n, run, ?_⟩
  unfold size
  rw [show a.m*(9*a.n+11) = 9*(a.m*a.n) + 11*a.m by ring] at bound
  rw [Nat.mul_add a.m, Nat.mul_one]
  omega

@[deprecated mulVec_time (since := "2026-12-21")]
alias mv_time := mulVec_time

@[deprecated mulVec_run (since := "2026-12-21")]
alias mv_run := mulVec_run

@[deprecated mulVec_work (since := "2026-12-21")]
alias mv_work := mulVec_work

end
end MatrixAlgorithms.Dense
