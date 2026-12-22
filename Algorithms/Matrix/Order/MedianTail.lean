import Algorithms.Matrix.Order.MedianWork
import Algorithms.Matrix.Operator.Family

/-! Reduce each nonempty row to its upper median and slide the remaining
arguments down after the vector. The tail may contain words as well as fields. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {m n w : ℕ} {s : D} {A : Dense.Mat m n} {l : Cells}

def tailSetup : Block :=
  .seq Dense.tableHeader <| .seq (.op (.load 19 0)) <|
  .seq (.op (.load 2 1)) <| .seq (.op (.copy 7 4)) <|
  .seq (.op (.load 21 5)) <| .seq (.op (.alu .wordAdd 20 ![5,1])) <|
  .seq (.op (.alu .wordAdd 17 ![20,21])) <| .seq (.op (.alu .wordAdd 4 ![17,19])) (.op (.copy 18 0))

def after (m n : ℕ) := 3+m*n+1

theorem tailSetup_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (Dense.tableEnc.encode ⟨m,n,A⟩ ++ Operator.cellsEnc.encode l))
    (fit : after m n+l.length+m+4*n+1 < 2^w) :
    ∃ t, Exec w tailSetup s t 13 ∧ Cursor 3 (after m n+l.length) m n 0 t ∧
      Holds t 3 (Dense.flat A) ∧ OutputsSlice t.mem (after m n) l ∧
      t.regs 20 = .inl (after m n) ∧ t.regs 21 = .inl l.length ∧ t.mem 0 = .inl m := by
  obtain ⟨left,right⟩ := MatrixAlgorithms.split input
  rw [Dense.table_length,zero_add,Operator.cells_encode,outputsSlice_cons] at right
  obtain ⟨len,cells⟩ := right
  have table := Dense.table_slice.mp left
  unfold after at fit
  obtain ⟨d,pre,h,mem⟩ := Dense.header_spec zero table (by change 3+m*n < 2^w; omega)
  have row : d.mem 0 = .inl m := (congrFun mem _).trans table.rows
  have col : d.mem 1 = .inl n := (congrFun mem _).trans table.cols
  refine ⟨_,pre.seq <|
    thenDo 7 (exec_read h.zero row (by omega) (decide_eq_true (by omega : m < 2^w))) <|
    thenDo 6 (exec_read (a := 1) (by exact h.one) col (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 5 (exec_copy (n := 3) (by exact h.first) (by omega)) <|
    thenDo 4 (exec_read (a := 3+m*n) (by exact h.next) ((congrFun mem _).trans len)
      (by omega) (decide_eq_true (by omega : l.length < 2^w))) <|
    thenDo 3 (exec_wordAdd (u := 3+m*n) (v := 1) (by exact h.next) (by exact h.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := after m n) (v := l.length) rfl rfl (by unfold after; omega)) <|
    thenDo 1 (exec_wordAdd (u := after m n+l.length) (v := m) rfl rfl (by unfold after; omega))
      (exec_copy (n := 0) (by exact h.zero) (by omega)),
    ⟨⟨h.one,rfl⟩,h.zero,rfl,by rw [Nat.mul_zero]; rfl,rfl,rfl,rfl⟩,
    fun i => (congrFun mem _).trans (table.data i),?_,rfl,rfl,row⟩
  exact fun i hi => (congrFun mem _).trans (cells i hi)

def slide : Block :=
  .seq (.op (.copy 4 1)) <| .seq (.op (.copy 2 19)) <| .seq (copy 17) <|
  .seq (.op (.alu .wordAdd 4 ![1,19])) <| .seq (.op (.copy 2 21)) (copy 20)

theorem slide_spec (h : Cursor 3 (after m n+l.length) m n m s)
    (a : s.regs 20 = .inl (after m n)) (b : s.regs 21 = .inl l.length)
    (len : s.mem 0 = .inl m) (x : Holds s (after m n+l.length) (medians A))
    (y : OutputsSlice s.mem (after m n) l) (valid : ∀ v ∈ l, admissible w v = true)
    (pos : 0 < n) (fit : after m n+l.length+m+4*n+1 < 2^w) :
    ∃ t, Exec w slide s t (7*m+7*l.length+10) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (vectorEnc.encode (List.ofFn (medians A)) ++ l) := by
  have bound : 1+m ≤ after m n := by
    have := Nat.le_mul_of_pos_right m pos
    unfold after
    omega
  let d := (s.set 4 (.inl 1)).set 2 (.inl m)
  obtain ⟨e,first,_,data,k,rest⟩ := copy_spec (s := d) (p := 1) (src := 17)
    (q := after m n+l.length) (z := fun i => .inr (medians A i))
    ⟨h.one,rfl⟩ rfl h.out (by decide) (by omega : m < 2^w) (by omega) (by omega)
    (by omega) x (fun _ => rfl)
  have right : OutputsSlice e.mem (after m n) l := keepSlice y (fun i _ => rest _ (by omega))
  have left : OutputsSlice e.mem 0 (vectorEnc.encode (List.ofFn (medians A))) :=
    vector_slice.mpr ⟨(rest 0 (by omega)).trans len,data⟩
  let f := (e.set 4 (.inl (1+m))).set 2 (.inl l.length)
  obtain ⟨t,last,tail,k',endMem⟩ := copySlice (s := f) (src := 20) (p := 1+m)
    (q := after m n) ⟨(k 1 (by decide)).trans h.one,rfl⟩ rfl ((k 20 (by decide)).trans a)
    (by decide) (by omega : l.length < 2^w) (by omega) (by omega) (.inr bound) rfl right valid
  rw [show 7*m+7*l.length+10 = 1+(1+(1+(m*7+2)+(1+(1+(1+(l.length*7+2)))))) by omega]
  refine ⟨_,(exec_copy h.one (by omega)).seq <|
    thenDo (1+(m*7+2)+(1+(1+(1+(l.length*7+2))))) (exec_copy (n := m) (by exact h.count) (by omega)) <|
    first.seq <| thenDo (1+(1+(l.length*7+2)))
      (exec_wordAdd ((k 1 (by decide)).trans h.one) ((k 19 (by decide)).trans h.count) (by omega)) <|
      thenDo (1+(l.length*7+2)) (exec_copy (n := l.length)
        (by exact (k 21 (by decide)).trans b) (by omega)) last,
    (k' 0 (by decide)).trans ((k 0 (by decide)).trans h.zero),
    joinSlices (keepSlice left ?_) ?_⟩
  · intro i hi
    rw [vector_length] at hi
    exact endMem _ (by omega)
  · rw [vector_length,zero_add,Nat.add_comm m]
    exact tail

def reduceRows : Block := .seq tailSetup (.seq loop slide)

theorem reduceRows_spec (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (Dense.tableEnc.encode ⟨m,n,A⟩ ++ Operator.cellsEnc.encode l))
    (valid : ∀ v ∈ l, admissible w v = true) (pos : 0 < n)
    (fit : after m n+l.length+m+4*n+1 < 2^w) :
    ∃ t, ExecWithin w reduceRows s t (medianTime m n+7*m+7*l.length+10) ∧
      t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (vectorEnc.encode (List.ofFn (medians A)) ++ l) := by
  obtain ⟨d,init,h,mat,tail,src,len,rows⟩ := tailSetup_spec zero input fit
  obtain ⟨e,run,data,cur,low⟩ := loop_spec h mat (by unfold after; omega) fit (by omega)
  have same (i : Reg) (ok : loop.ops.all (fun o => decide (Frame.destination o ≠ some i))) :=
    Frame.reg_of_untouched run i (fun o ho => of_decide_eq_true (List.all_eq_true.mp ok o ho))
  obtain ⟨t,finish,result⟩ := slide_spec cur ((same 20 (by decide)).trans src) ((same 21 (by decide)).trans len)
    ((low 0 (by unfold after; omega)).trans rows) data
    (keepSlice tail (fun _ hi => low _ (by omega))) valid pos fit
  exact ⟨_,(init.within.seq (run.seq finish.within)).mono (by unfold medianTime; omega),result⟩

end
end MatrixAlgorithms.Tournament
