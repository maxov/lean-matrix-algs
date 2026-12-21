import MatrixAlgorithms.COO.Layout

/-! Uniform sparse multiplication with a separate output vector. The explicit
instruction count is independent of the number of columns. The width must
accommodate the entire input as well as the output. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {w z : ℕ}

def setup : Block :=
  .seq prepare <|
  .seq (.op (.alu .wordAdd 4 ![16,1])) <| .seq (.op (.alu .wordAdd 13 ![16,1]))
  (.op (.store 16 14))

def program : Block := .seq setup product

theorem setup_spec (a : Input) (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl a.z)
    (hm : s.mem (height a.z) = .inl a.m) (hn : s.mem (width a.z) = .inl a.n)
    (fit : size a+1+a.m < 2^w) :
    ∃ d, Exec w setup s d 17 ∧ Pointers d a.z 1 (columns a.z) (weights a.z)
      (width a.z+1) (size a+1) ∧ d.regs 13 = .inl (size a+1) ∧ d.regs 14 = .inl a.m ∧
      d.regs 16 = .inl (size a) ∧ d.mem (size a) = .inl a.m ∧
      ∀ i ≠ size a, d.mem i = s.mem i := by
  obtain ⟨v,start,h,mem⟩ := prepare_spec a zero num hm hn fit
  have endPtr : size a+1 < 2^w := by omega
  have wm : a.m < 2^w := by omega
  have dest := exec_wordAdd (x := v) (dst := 4) (a := 16) (b := 1)
    (u := size a) (v := 1) (by exact h.endPtr) (by exact h.one) endPtr
  have cur := exec_wordAdd (x := v.set 4 (.inl (size a+1))) (dst := 13) (a := 16) (b := 1)
    (u := size a) (v := 1) (by exact h.endPtr) (by exact h.one) endPtr
  let d := (v.set 4 (.inl (size a+1))).set 13 (.inl (size a+1))
  have store := Exec.store (x := d) (k := w) (addr := 16) (src := 14) (a := size a)
    (by change address w (v.regs 16) = _; simp [address,h.endPtr, show size a < 2^w by omega])
    (by change admissible w (v.regs 14) = true; rw [h.rows]; exact decide_eq_true wm)
  refine ⟨d.write (size a) (.inl a.m), ?_, ?_, rfl, h.rows, h.endPtr, by simp [Data.write], ?_⟩
  · have run := start.seq (dest.seq (cur.seq store))
    change Exec w setup s (d.write (size a) (v.regs 14)) 17 at run
    rwa [h.rows] at run
  · exact ⟨⟨h.one,h.len⟩, h.row,h.col,h.val,h.vec,rfl⟩
  · intro i hi
    exact (Function.update_of_ne hi _ _).trans (congrFun mem i)

def ready : Rep real 24 Input := fun w a s =>
  entry enc w a s ∧ size a + 1 + a.m < 2^w

/-- Exact block count before halt. Only the output interval in memory
may change. Register zero points at the input and scratch may be dirty. -/
theorem mulVec_call (a : Input) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (enc.encode a)) (fit : size a + 1 + a.m < 2^w) :
    ∃ t, Exec w program s t (4*a.m + 16*a.z + 24) ∧
      slice 16 vectorEnc w (mulVec a) t ∧ Outside s t (size a) (a.m+1) := by
  obtain ⟨num, mat, hm, hn, vec⟩ := unpack (a := a) input
  obtain ⟨d, start, pointers, cur, rows, ret, len, rest⟩ := setup_spec a zero num hm hn fit
  have h : width a.z + 1 + a.n = size a := rfl
  have hv : weights a.z+a.z < size a := by unfold width height at h; omega
  have hc : columns a.z+a.z < size a := by unfold weights at hv; omega
  have hr : 1+a.z < size a := by unfold columns at hc; omega
  have data : Arrays d 1 (columns a.z) (weights a.z) a.A :=
    ⟨fun i => (rest _ (by omega)).trans (mat.row i),
     fun i => (rest _ (by omega)).trans (mat.col i),
     fun i => (rest _ (by omega)).trans (mat.weight i)⟩
  obtain ⟨t, run, _, out, _, frame⟩ := product_spec (x := a.x) pointers cur rows data
    (fun i => (rest _ (by omega)).trans (vec i)) (by omega) (by omega) (by omega) (by omega) fit
  have call := start.seq run
  rw [show 17+(4*a.m+16*a.z+7) = 4*a.m+16*a.z+24 by omega] at call
  refine ⟨t, call,
    vector_result ((frame.reg 16 (by decide)).trans ret) (by omega)
      ((frame.mem _ (by simp)).trans len) out, ?_⟩
  intro i hi
  exact (frame.mem i (by simp; omega)).trans (rest _ (by omega))

/-- The assembled code takes exactly one more instruction than the live
block. The suffix need not be empty or initialized. -/
theorem mulVec_exact (a : Input) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (enc.encode a))
    (wide : 8 ≤ w) (fit : size a + 1 + a.m < 2^w) :
    ExecutesSlice (M := real) w (program.program 16) ⟨0,s⟩
      (vectorEnc.encode (mulVec a)) (4*a.m + 16*a.z + 25) := by
  obtain ⟨_,run,out,_⟩ := mulVec_call a zero input fit
  exact out.halt run (lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide))

/-- Initialized block contract. For calls on live memory see `mulVec_call`. -/
theorem mulVec_time : Realizes program ready (slice 16 vectorEnc) result
    (fun a => 4*a.m + 16*a.z + 24)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧ Outside s t (size a) (a.m+1)) := by
  rintro w a _ ⟨⟨_, _, rfl⟩, fit⟩
  obtain ⟨t,run,out,frame⟩ := mulVec_call a (s := initial (enc.encode a)) rfl (initial_slice _) fit
  exact ⟨t,run.within,out,a,initial_slice _,frame⟩

/-- Width accounts for the entire right operand even when only a few of
its entries are read. Use `mulVec_work` to charge only rows and entries. -/
def extent (a : Input) := size a + a.m

theorem init (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (extent a) ≤ w)
    (fit : InputFits w (enc.encode a)) : ready w a (initial (enc.encode a)) := by
  obtain ⟨wide, room⟩ := space_of_width hw
  unfold extent at room
  exact ⟨⟨wide,fit,rfl⟩, by omega⟩

theorem mulVec_run (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (extent a) ≤ w)
    (fit : InputFits w (enc.encode a)) :
    ∃ n, ExecutesSlice (M := real) w (program.program 16) (.initList (.inl 0) (enc.encode a))
      (vectorEnc.encode (result a)) n ∧ n ≤ 4*a.m + 16*a.z + 25 :=
  mulVec_time.executesSlice (init a hw fit)
    (lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

/-- Linear in rows and stored entries, including when n dominates both. -/
theorem mulVec_work : UniformComputableInO enc vectorEnc result (fun a => a.m+a.z) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (extent a) ≤ w) :=
  mulVec_time.workAt (c := 25) (by decide) (by decide) (fun a _ => init a) (fun _ => by omega)

/-- For clients that need one size function for both work and width. -/
theorem mulVec_work_extent : RealComputableInO result (· + 1) extent := by
  apply mulVec_time.work (k := 8) (c := 25) (by decide) (by decide) (by decide)
  · exact fun a _ => init a
  · intro a; unfold extent size width height weights columns; omega

@[deprecated mulVec_time (since := "2026-12-21")]
alias mv_time := mulVec_time

@[deprecated mulVec_run (since := "2026-12-21")]
alias mv_run := mulVec_run

@[deprecated mulVec_work_extent (since := "2026-12-21")]
alias mv_work := mulVec_work_extent

@[deprecated mulVec_work (since := "2026-12-21")]
alias mv_sparse := mulVec_work

end
end MatrixAlgorithms.COO
