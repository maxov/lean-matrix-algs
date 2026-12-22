import Algorithms.Matrix.Indexed.EmitLevel
import Algorithms.Machine.Record.Fold

/-! Stream all levels into a packed owner table. The running offset
advances by the number of vertices, even when a label is unused. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n b p q a k : ℕ} {s : D} {x : Fin n → Fin n}

structure Cursor (n b p q a k : ℕ) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  dst : s.regs 4 = .inl p
  src : s.regs 5 = .inl q
  offset : s.regs 6 = .inl b
  start : s.regs 7 = .inl a
  count : s.regs 12 = .inl k

def step : Block :=
  .seq writeShift <| .seq (.op (.alu .wordAdd 5 ![5,2])) <|
  .seq (.op (.alu .wordAdd 6 ![6,2])) (.op (.alu .wordSub 12 ![12,1]))

theorem step_spec (h : Cursor n b p q a (k+1) s) (room : p+n+1 < 2^w)
    (before : q+n ≤ p) (small : b+n < 2^w) (fit : k+1 < 2^w) (data : OutputsSlice s.mem q (words x)) :
    ∃ t, ExecWithin w step s t (n*8+10) ∧ Cursor n (b+n) (p+n+1) (q+n) a k t ∧
      OutputsSlice t.mem p (shift b x) ∧ Outside s t p (n+1) := by
  obtain ⟨d,write,dst,out,keep,rest⟩ :=
    writeShift_spec h.toBounds h.zero h.dst room h.src h.offset before small.le data
  have unit := (keep 1 (by decide) (by decide)).trans h.one
  have len := (keep 2 (by decide) (by decide)).trans h.len
  have move := exec_wordAdd (dst := 5) ((keep 5 (by decide) (by decide)).trans h.src) len
    (by omega : q+n < 2^w)
  have add := exec_wordAdd (x := d.set 5 (.inl (q+n))) (dst := 6) (a := 6) (b := 2)
    ((keep 6 (by decide) (by decide)).trans h.offset) len small
  have dec := exec_wordSub (s := (d.set 5 (.inl (q+n))).set 6 (.inl (b+n))) (a := 12) (b := 1)
    (dst := 12) ((keep 12 (by decide) (by decide)).trans h.count) unit fit (by omega)
  rw [Nat.add_sub_cancel] at dec
  exact ⟨_,(write.seq (move.seq (add.seq dec))).within,
    ⟨⟨unit,len⟩,(keep 0 (by decide) (by decide)).trans h.zero,dst,rfl,rfl,
      (keep 7 (by decide) (by decide)).trans h.start,rfl⟩,out,rest⟩

def scan : Block := .loop (belowLength 0 12) step

theorem scan_spec (xs : List (Fin n → Fin n)) (h : Cursor n b p q a xs.length s)
    (room : p+xs.length*(n+1) < 2^w) (before : q+xs.length*n ≤ p)
    (small : b+xs.length*n < 2^w) (data : OutputsSlice s.mem q (xs.flatMap words)) :
    ∃ t, ExecWithin w scan s t (xs.length*(n*8+12)+2) ∧ t.regs 7 = .inl a ∧
      OutputsSlice t.mem p (rows b xs) ∧ Outside s t p (xs.length*(n+1)) := by
  induction xs generalizing s b p q with
  | nil =>
    have g := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w) h.zero h.count
    simp only [scan,List.length_nil,zero_mul,zero_add]
    exact ⟨s,Cslib.Program.ExecWithin.loop_exit g,h.start,fun _ lt => by simp [rows] at lt,fun _ _ => rfl⟩
  | cons x xs ih =>
    have len : (words x).length = n := List.length_ofFn
    simp only [List.length_cons,Nat.succ_mul,Nat.mul_add xs.length,Nat.mul_one] at room before small ⊢
    rw [List.flatMap_cons] at data
    obtain ⟨first,tail⟩ := splitCells data
    rw [len] at tail
    have fit : xs.length+1 < 2^w := by omega
    have yes := wordLt_eval (Nat.two_pow_pos w) fit h.zero h.count
    obtain ⟨d,run,cur,out,rest⟩ := step_spec h (by omega) (by omega) (by omega) fit first
    have restData := Record.keepSlice (other := d.mem) tail (by
      intro j _ hi
      rw [Record.cells_length words (fun _ => List.length_ofFn)] at hi
      exact rest j (.inl (by omega)))
    obtain ⟨t,go,ret,arr,frame⟩ := ih cur (by rw [Nat.mul_add,Nat.mul_one]; omega)
      (by omega) (by omega) restData
    unfold scan at go ⊢
    rw [Nat.mul_add xs.length] at go
    refine ⟨_,(Cslib.Program.ExecWithin.loop_iter yes run go).mono (by omega),ret,?_,?_⟩
    · have size : (shift b x).length = n+1 := by simp [shift]
      rw [rows]
      refine joinSlices (Record.keepSlice out ?_) ?_
      · intro j _ hi
        rw [size] at hi
        exact frame j (.inl (by omega))
      rw [size,← Nat.add_assoc]
      exact arr
    intro j hj
    rw [Nat.mul_add,Nat.mul_one] at frame
    exact (frame j (by omega)).trans (rest j (by omega))

def table : Block := .seq writeBlank scan

theorem table_spec (xs : List (Fin n → Fin n)) (h : Cursor n 1 p q p xs.length s)
    (val : s.regs 14 = .inl (xs.length*n+1))
    (room : p+(xs.length+1)*(n+1) < 2^w) (before : q+xs.length*n ≤ p)
    (data : OutputsSlice s.mem q (xs.flatMap words)) :
    ∃ t, ExecWithin w table s t (xs.length*(n*8+12)+n*6+9) ∧ t.regs 7 = .inl p ∧
      OutputsSlice t.mem p (blank n xs.length ++ rows 1 xs) ∧
      Outside s t p ((xs.length+1)*(n+1)) := by
  rw [Nat.succ_mul] at room ⊢
  have le := Nat.mul_le_mul_left xs.length (Nat.le_succ n)
  obtain ⟨d,init,dst,first,k,fr⟩ := writeBlank_spec (w := w) h.toBounds h.zero h.dst
    (by omega) val (by omega)
  have cur : Cursor n 1 (p+n+1) q p xs.length d :=
    ⟨⟨(k 1 (by decide) (by decide)).trans h.one,(k 2 (by decide) (by decide)).trans h.len⟩,
      (k 0 (by decide) (by decide)).trans h.zero,dst,(k 5 (by decide) (by decide)).trans h.src,
      (k 6 (by decide) (by decide)).trans h.offset,(k 7 (by decide) (by decide)).trans h.start,
      (k 12 (by decide) (by decide)).trans h.count⟩
  obtain ⟨t,run,ret,out,rest⟩ := scan_spec (w := w) xs cur (by omega) (by omega) (by omega)
    (Record.keepSlice data (by
      intro j _ hi
      rw [Record.cells_length words (fun _ => List.length_ofFn)] at hi
      exact fr _ (.inl (by omega))))
  have size : (blank n xs.length).length = n+1 := by simp [blank]
  refine ⟨t,(init.within.seq run).mono (by omega),ret,joinSlices (Record.keepSlice first ?_) ?_,?_⟩
  · intro j _ hi
    rw [size] at hi
    exact rest _ (.inl (by omega))
  · rw [size,← Nat.add_assoc]
    exact out
  intro j hj
  exact (rest j (by omega)).trans (fr j (by omega))

end MatrixAlgorithms.Indexed.Levels
