import Algorithms.Matrix.RowMajor.Output

/-! Transpose a contiguous matrix, including both dimension words.
Only a live output index can cause a division or remainder instruction. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {m n p q w : ℕ} {s : D} {A : Mat m n}

def transEntry : Block :=
  .seq (.op (.alu .wordMod 8 ![3,14])) <| .seq (.op (.alu .wordDiv 9 ![3,14])) <|
  .seq (.op (.alu .wordMul 8 ![13,8])) <| .seq (.op (.alu .wordAdd 9 ![9,8]))
    (loadAt 8 10 5 9)

/-- Both memory orders are supported. This permits a return pass
to overwrite an obsolete input with the transpose of a later table. -/
theorem trans_disjoint (head : Bounds s (n*m)) (rows : s.regs 14 = .inl m) (cols : s.regs 13 = .inl n)
    (dest : s.regs 4 = .inl p) (src : s.regs 5 = .inl q)
    (hm : m < 2^w) (hn : n < 2^w)
    (safe : q+m*n ≤ p ∨ p+n*m ≤ q) (room : q+m*n ≤ 2^w) (fit : p+n*m < 2^w)
    (data : Holds s q (flat A)) :
    ∃ t, Exec w (update transEntry) s t (1+(n*m*11+2)) ∧
      Writes w (update transEntry) s p (n*m) ∧
      Holds t p (flat A.transpose) ∧ Keep s t ∧ Outside s t p (n*m) := by
  apply update_spec (b := 6) head dest (by omega) fit.le rfl
  intro l d h
  let i := l.modNat
  let j := l.divNat
  have hr := (h.keep 14 (by decide)).trans rows
  have hc := (h.keep 13 (by decide)).trans cols
  have off := offset_lt i j
  have hl : l.val < 2^w := by omega
  have pos : 0 < m := Nat.zero_lt_of_lt i.isLt
  have lo := exec_wordMod (dst := 8) h.idx hr hl hm pos
  have hi := exec_wordDiv (s := d.set 8 (.inl i.val)) (dst := 9) (a := 3) (b := 14)
    (i := l.val) (j := m) (by exact h.idx) (by exact hr) hl hm pos
  let e := (d.set 8 (.inl i.val)).set 9 (.inl j.val)
  have mul := exec_wordMul (s := e) (dst := 8) (a := 13) (b := 8)
    (i := n) (j := i.val) (by exact hc) rfl hn (i.isLt.trans hm) (by omega)
  have add := exec_wordAdd (x := e.set 8 (.inl (n*i.val))) (dst := 9) (a := 9) (b := 8)
    (u := j.val) (v := n*i.val) rfl rfl (by omega : j.val+n*i.val < 2^w)
  let f := (e.set 8 (.inl (n*i.val))).set 9 (.inl (j.val+n*i.val))
  have read := exec_loadFieldAt (s := f) (dst := 8) (tmp := 10) (base := 5) (index := 9)
    (a := q) (i := j.val+n*i.val) (by exact (h.keep 5 (by decide)).trans src) rfl
    (by omega : q+(j.val+n*i.val) < 2^w) ((h.rest _ (by omega)).trans (cell data i j))
  refine ⟨_,(lo.seq (hi.seq (mul.seq (add.seq read)))),rfl,h.idx,?_,rfl⟩
  intro k hk
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hk
  simp [f,e,Data.set,h8,h9,h10]

theorem trans_spec (head : Bounds s (n*m)) (rows : s.regs 14 = .inl m) (cols : s.regs 13 = .inl n)
    (dest : s.regs 4 = .inl p) (src : s.regs 5 = .inl q)
    (hm : m < 2^w) (hn : n < 2^w) (safe : q+m*n ≤ p) (fit : p+n*m < 2^w)
    (data : Holds s q (flat A)) :
    ∃ t, Exec w (update transEntry) s t (1+(n*m*11+2)) ∧
      Writes w (update transEntry) s p (n*m) ∧
      Holds t p (flat A.transpose) ∧ Keep s t ∧ Outside s t p (n*m) :=
  trans_disjoint head rows cols dest src hm hn (.inl safe) (by omega) fit data

def transSetup : Block :=
  .seq tableHeader <| .seq (.op (.load 14 0)) <| .seq (.op (.load 13 1)) <|
  .seq (.op (.alu .wordAdd 16 ![5,0])) <| .seq (.op (.alu .wordAdd 5 ![4,0]))
    (.op (.alu .wordAdd 4 ![16,0]))

def transProgram : Block := .seq transSetup (.seq writeHeader (update transEntry))

theorem transSetup_spec {a : Table} (zero : s.regs 0 = .inl 0)
    (h : Stored s 0 a) (hm : a.m < 2^w) (hn : a.n < 2^w) (fit : 3+a.m*a.n < 2^w) :
    ∃ d, Exec w transSetup s d 10 ∧ Bounds d (a.n*a.m) ∧ d.regs 4 = .inl (3+a.m*a.n) ∧
      d.regs 5 = .inl 3 ∧ d.regs 13 = .inl a.n ∧ d.regs 14 = .inl a.m ∧
      d.regs 16 = .inl (3+a.m*a.n) ∧ d.mem = s.mem := by
  obtain ⟨d,run,hdr,mem⟩ := header_spec zero h fit
  unfold transSetup
  refine ⟨_,thenDo 5 run <|
    thenDo 4 (exec_read hdr.zero ((congrFun mem _).trans h.rows) (Nat.two_pow_pos w)
      (decide_eq_true hm)) <|
    thenDo 3 (exec_read (a := 1) (by exact hdr.one) ((congrFun mem _).trans h.cols)
      (by omega) (decide_eq_true hn)) <|
    thenDo 2 (exec_wordAdd (u := 3+a.m*a.n) (v := 0) (by exact hdr.next) (by exact hdr.zero) fit) <|
    thenDo 1 (exec_wordAdd (u := 3) (v := 0) (by exact hdr.first) (by exact hdr.zero) (by omega))
      (exec_wordAdd (u := 3+a.m*a.n) (v := 0) rfl (by exact hdr.zero) fit),
    ⟨hdr.one, by rw [Nat.mul_comm a.n a.m]; exact hdr.len⟩,rfl,rfl,rfl,rfl,rfl,mem⟩

theorem trans_time : Realizes transProgram (withSpace tableEnc) (slice 16 tableEnc)
    transpose (fun a => 11*(a.m*a.n)+19)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (tableEnc.encode a) ∧
      Outside s t (3+a.m*a.n) (3+a.m*a.n)) := by
  rintro w a _ ⟨⟨_,fit,rfl⟩,space⟩
  rw [table_length] at space
  have stored := table_slice.mp (initial_slice (tableEnc.encode a))
  obtain ⟨hm, hn⟩ := dimensions (a := a) (w := w) fit.2
  obtain ⟨d,start,head,base,src,cols,rows,ptr,mem⟩ :=
    transSetup_spec rfl stored hm hn (by omega)
  have room : 3+a.m*a.n+3+a.n*a.m < 2^w := by rw [Nat.mul_comm a.n a.m]; omega
  obtain ⟨e,header,out,live,rest⟩ := writeHeader_spec head base cols rows hn hm room
  have data : Holds e 3 (flat a.A) := fun i =>
    (rest _ (by omega)).trans ((congrFun mem _).trans (stored.data i))
  obtain ⟨t,run,_,result,keep,frame⟩ := trans_spec
    ⟨(live 1 (by decide)).trans head.one,(live 2 (by decide)).trans head.len⟩
    ((live 14 (by decide)).trans rows) ((live 13 (by decide)).trans cols) out.base
    ((live 5 (by decide)).trans src) hm hn (by omega) room data
  have ret := (keep 16 (by decide)).trans ((live 16 (by decide)).trans ptr)
  obtain ⟨answer,outside⟩ := out.finish (B := a.A.transpose) ret room hn hm rest result frame
  rw [Nat.mul_comm a.n a.m] at outside
  refine ⟨t,(start.within.seq (header.within.seq run.within)).mono ?_,answer,a,initial_slice _,?_⟩
  · dsimp
    rw [Nat.mul_comm a.n a.m]
    omega
  · exact fun i hi => (outside i hi).trans (congrFun mem i)

theorem trans_work : RealComputableInO transpose (· + 1) (fun a => a.m*a.n) := by
  apply trans_time.work (k := 8) (c := 20) (by decide) (by decide) (by decide)
  · intro a w hw fit
    refine ⟨entry_init tableEnc (fun a => a.m*a.n) _ _ hw fit, ?_⟩
    rw [table_length]
    have := (space_of_width hw).2
    omega
  · intro a; omega

end
end MatrixAlgorithms.Dense
