import MatrixAlgorithms.RowMajor

/-! Trace by a strided reduction. Only diagonal cells are read. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Square where
  n : ℕ
  A : Mat n n

def Square.table (a : Square) : Table := ⟨a.n,a.n,a.A⟩
def squareEnc : ValueEncoding real Square := tableEnc.comap Square.table (by
  rintro ⟨n,A⟩ ⟨m,B⟩ h
  simp [Square.table] at h
  obtain ⟨rfl,eq⟩ := h
  simp_all)

instance : RealEncodable Square := ⟨squareEnc⟩

def traceEntry : Block :=
  .seq (.op (.alu .wordMul 9 ![2,3])) <| .seq (.op (.alu .wordAdd 9 ![3,9]))
    (loadAt 8 10 4 9)

theorem trace_spec {w n p : ℕ} {s : D} {A : Mat n n} (head : Bounds s n)
    (base : s.regs 4 = .inl p) (fit : n < 2^w) (room : p+n*n ≤ 2^w)
    (data : Holds s p (flat A)) :
    ∃ t, ExecWithin w (reduce traceEntry) s t (8*n+4) ∧
      t.regs 11 = .inr A.trace ∧ Keep s t ∧ t.mem = s.mem := by
  rw [show 8*n+4 = 1+(1+(n*(4+4)+2)) by omega]
  apply reduce_spec (b := 4) (fun i => A i i) head fit
  intro i d keep mem idx
  have off := offset_lt i i
  have len := (keep 2 (by decide)).trans head.len
  have mul := exec_wordMul (dst := 9) len idx fit (by omega) (by omega)
  have add := exec_wordAdd (x := d.set 9 (.inl (n*i.val))) (dst := 9) (a := 3) (b := 9)
    (u := i.val) (v := n*i.val) (by exact idx) rfl (by omega : i.val+n*i.val < 2^w)
  let e := (d.set 9 (.inl (n*i.val))).set 9 (.inl (i.val+n*i.val))
  have read := exec_loadFieldAt (s := e) (dst := 8) (tmp := 10) (base := 4) (index := 9)
    (a := p) (i := i.val+n*i.val) (by exact (keep 4 (by decide)).trans base) rfl
    (by omega : p+(i.val+n*i.val) < 2^w) ((congrFun mem _).trans (cell data i i))
  refine ⟨_,(mul.seq (add.seq read)).within,rfl,idx,rfl,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  simp [e,Data.set,h8,h9,h10]

def traceBlock : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 4 (.word 3))) (reduce traceEntry)

def traceProgram : Block := .seq traceBlock (.op (.store 0 11))

theorem trace_time : Realizes traceProgram (entry squareEnc) (slice 0 encReal)
    (fun a => a.A.trace) (fun a => 8*a.n+8) (Frame Set.univ {0}) := by
  have block : Realizes traceBlock (entry squareEnc) (scalarRegs 0 11)
      (fun a => a.A.trace) (fun a => 8*a.n+7) (Frame Set.univ ∅) := by
    rintro w a _ ⟨wide,⟨size,valid⟩,rfl⟩
    let s := initial (squareEnc.encode a)
    have h : Stored s 0 a.table := table_slice.mp (initial_slice _)
    change (tableEnc.encode a.table).length ≤ 2^w at size
    rw [table_length] at size
    have fit : a.n < 2^w := (dimensions (a := a.table) (w := w) valid).1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    have read := exec_read (s := s) (addr := 0) (dst := 2) (v := .inl a.n) rfl h.rows
      (Nat.two_pow_pos w) (decide_eq_true fit)
    let d := ((s.set 2 (.inl a.n)).set 1 (.inl 1)).set 4 (.inl 3)
    obtain ⟨t,run,acc,keep,mem⟩ := trace_spec (s := d) (p := 3) (A := a.A)
      ⟨rfl,rfl⟩ rfl fit size h.data
    refine ⟨t,?_,⟨(keep 0 (by decide)).trans rfl,acc⟩,⟨by simp, fun j _ => congrFun mem j⟩⟩
    exact (read.within.seq ((exec_word (dst := 1) (by omega : 1 < 2^w)).within.seq
      ((exec_word (dst := 4) (by omega : 3 < 2^w)).within.seq run))).mono (by dsimp; omega)
  simpa [traceProgram] using block.compFrame (storeScalar 0 11)

theorem trace_work : RealComputableInO (fun a : Square => a.A.trace) (· + 1) Square.n :=
  trace_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init squareEnc _) (fun _ => by omega)

end
end MatrixAlgorithms.Dense
