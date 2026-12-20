import MatrixAlgorithms.SparseInput
import MatrixAlgorithms.DenseInput

/-! Uniform sparse multiplication with a separate output vector. The explicit
instruction count is independent of the number of columns. The width must
accommodate the entire input as well as the output. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {w z : ℕ}

def locate : Block :=
  .seq Vector.header <| .seq (.op (.const 7 (.word 1))) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.alu .wordAdd 6 ![5,2])) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.alu .wordAdd 14 ![6,2]))
  (.op (.alu .wordAdd 12 ![14,1]))

structure Located (s : D) (z : ℕ) : Prop extends Bounds s z where
  zero : s.regs 0 = .inl 0
  row : s.regs 7 = .inl 1
  col : s.regs 5 = .inl (columns z)
  val : s.regs 6 = .inl (weights z)
  h : s.regs 14 = .inl (height z)
  w : s.regs 12 = .inl (width z)

theorem locate_spec (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl z)
    (fit : width z < 2^w) :
    ∃ d, Exec w locate s d 10 ∧ Located d z ∧ d.mem = s.mem := by
  unfold width height weights columns at fit
  have head := Vector.header_spec zero num (by omega : z+1 < 2^w)
  unfold locate
  refine ⟨_, thenDo 6 head <| thenDo 5 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 4 (exec_wordAdd (u := z+1) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 3 (exec_wordAdd (u := z+2) (v := z) ?_ ?_ (by omega)) <|
    thenDo 2 (exec_wordAdd (u := z+2+z) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z+2+z+1) (v := z) ?_ ?_ (by omega))
      (exec_wordAdd (u := height z) (v := 1) ?_ ?_ fit), ?_, rfl⟩
  all_goals first | rfl | exact ⟨⟨rfl,rfl⟩, zero, rfl,rfl,rfl,rfl,rfl⟩

/-- Resolve the right operand and the first cell after it. Additional operands
can follow, so no destination cell has been written yet. -/
def prepare : Block :=
  .seq locate <| .seq (.op (.load 14 14)) <| .seq (.op (.load 16 12)) <|
  .seq (.op (.alu .wordAdd 12 ![12,1])) (.op (.alu .wordAdd 16 ![12,16]))

structure Prepared (a : Input) (d : D) : Prop extends Bounds d a.z where
  zero : d.regs 0 = .inl 0
  row : d.regs 7 = .inl 1
  col : d.regs 5 = .inl (columns a.z)
  val : d.regs 6 = .inl (weights a.z)
  vec : d.regs 12 = .inl (width a.z+1)
  rows : d.regs 14 = .inl a.m
  endPtr : d.regs 16 = .inl (size a)

theorem prepare_spec (a : Input) (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl a.z)
    (hm : s.mem (height a.z) = .inl a.m) (hn : s.mem (width a.z) = .inl a.n)
    (fit : size a+1+a.m < 2^w) :
    ∃ d, Exec w prepare s d 14 ∧ Prepared a d ∧ d.mem = s.mem := by
  have wm : a.m < 2^w := by omega
  unfold size at fit
  have wn : a.n < 2^w := by omega
  have hw : width a.z < 2^w := by omega
  obtain ⟨t, start, h, mem⟩ := locate_spec zero num hw
  have rows := exec_read (dst := 14) h.h ((congrFun mem _).trans hm)
    (by unfold width at hw; omega : height a.z < 2^w) (decide_eq_true wm)
  have cols := exec_read (s := t.set 14 (.inl a.m)) (dst := 16) (addr := 12) (v := .inl a.n)
    (by exact h.w) ((congrFun mem _).trans hn) hw (decide_eq_true wn)
  let u := (t.set 14 (.inl a.m)).set 16 (.inl a.n)
  have base := exec_wordAdd (x := u) (dst := 12) (a := 12) (b := 1) (u := width a.z) (v := 1)
    (by exact h.w) (by exact h.one) (by omega : width a.z + 1 < 2^w)
  have endInput := exec_wordAdd (x := u.set 12 (.inl (width a.z+1))) (dst := 16)
    (a := 12) (b := 16) (u := width a.z+1) (v := a.n) rfl rfl
    (by unfold size; omega : size a < 2^w)
  exact ⟨_, start.seq (rows.seq (cols.seq (base.seq endInput))),
    ⟨⟨h.one,h.len⟩,h.zero,h.row,h.col,h.val,rfl,rfl,rfl⟩,mem⟩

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

def result (a : Input) := List.ofFn (a.A.matrix.mulVec a.x)

def ready : Rep real 24 Input := fun w a s =>
  entry enc w a s ∧ size a + 1 + a.m < 2^w

theorem mv_time : Realizes program ready (slice 16 vectorEnc) result
    (fun a => 4*a.m + 16*a.z + 24)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧ Outside s t (size a) (a.m+1)) := by
  rintro w a _ ⟨⟨_, _, rfl⟩, fit⟩
  obtain ⟨num, mat, hm, hn, vec⟩ := unpack (a := a) (initial_slice _)
  obtain ⟨d, start, pointers, cur, rows, ret, len, rest⟩ := setup_spec a rfl num hm hn fit
  have h : width a.z + 1 + a.n = size a := rfl
  have hv : weights a.z+a.z < size a := by unfold width height at h; omega
  have hc : columns a.z+a.z < size a := by unfold weights at hv; omega
  have hr : 1+a.z < size a := by unfold columns at hc; omega
  have data : Arrays d 1 (columns a.z) (weights a.z) a.A :=
    ⟨fun i => (rest _ (by omega)).trans (mat.row i),
     fun i => (rest _ (by omega)).trans (mat.col i),
     fun i => (rest _ (by omega)).trans (mat.weight i)⟩
  obtain ⟨t, run, out, _, frame⟩ := product_spec (x := a.x) pointers cur rows data
    (fun i => (rest _ (by omega)).trans (vec i)) (by omega) (by omega) (by omega) (by omega) fit
  refine ⟨t, (start.within.seq run).mono (by dsimp; omega),
    vector_result ((frame.reg 16 (by decide)).trans ret) (by omega)
      ((frame.mem _ (by simp)).trans len) out, a, initial_slice _, ?_⟩
  intro i hi
  exact (frame.mem i (by simp; omega)).trans (rest _ (by omega))

/-- The size parameter charges rows and stored entries. Width accounts for
the entire right operand even when only a few of its entries are read. -/
def extent (a : Input) := size a + a.m

theorem init (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (extent a) ≤ w)
    (fit : InputFits w (enc.encode a)) : ready w a (initial (enc.encode a)) := by
  obtain ⟨wide, room⟩ := space_of_width hw
  unfold extent at room
  exact ⟨⟨wide,fit,rfl⟩, by omega⟩

theorem mv_run (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (extent a) ≤ w)
    (fit : InputFits w (enc.encode a)) :
    ∃ n, ExecutesSlice (M := real) w (program.program 16) (.initList (.inl 0) (enc.encode a))
      (vectorEnc.encode (result a)) n ∧ n ≤ 4*a.m + 16*a.z + 25 :=
  mv_time.executesSlice (init a hw fit)
    (lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

theorem mv_sparse : UniformComputableInO enc vectorEnc result (fun a => a.m+a.z) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (extent a) ≤ w) :=
  mv_time.workAt (c := 25) (by decide) (by decide) (fun a _ => init a) (fun _ => by omega)

theorem mv_work : RealComputableInO result (· + 1) extent := by
  apply mv_time.work (k := 8) (c := 25) (by decide) (by decide) (by decide)
  · exact fun a _ => init a
  · intro a; unfold extent size width height weights columns; omega

end
end MatrixAlgorithms.COO
