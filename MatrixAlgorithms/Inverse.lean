import MatrixAlgorithms.CheckedInverse

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

structure Square where
  n : ℕ
  A : Mat n n

def Square.table (a : Square) : Table := ⟨a.n,a.n,a.A⟩

def squareEnc : ValueEncoding real Square :=
  tableEnc.comap Square.table (by
    rintro ⟨n,A⟩ ⟨m,B⟩ h
    have : n = m := congrArg Table.m h
    subst m
    simp [Square.table] at h
    rw [h])

def invert (a : Square) : Square := ⟨a.n,a.A⁻¹⟩

theorem keeps {c : Block} {b : ℕ} (run : Exec w c s t b) (i : Reg)
    (test : c.ops.all (fun o => decide (Frame.destination o ≠ some i))) :
    t.regs i = s.regs i :=
  Frame.reg_of_untouched run.within i fun o ho => of_decide_eq_true (List.all_eq_true.mp test o ho)

/-- Both elimination programs fit a constant number of square buffers. -/
theorem square_space (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    64 * (n+1)^2 ≤ 2^w := by
  unfold Cslib.WordRAM.logWidth at hw
  have h : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) n
  calc
    _ ≤ 2^6 * (2^(Nat.log 2 n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cubic_terms (n : ℕ) : n ≤ n^3 ∧ n^2 ≤ n^3 := by
  by_cases hn : n = 0
  · simp [hn]
  exact ⟨by simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (show 1 ≤ 3 by decide),
    Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by decide)⟩

def invProgram : Block :=
  .seq transSetup <| .seq writeHeader <| .seq (.op (.copy 6 4)) inverse

abbrev lastCell (n : ℕ) := 3+n*n

def ready : Rep real 24 Square := fun w a s =>
  s.regs 0 = .inl 0 ∧ Stored s 0 a.table ∧ Space w a.n 3 (lastCell a.n+3)

theorem compute {a : Square} (h : ready w a s) :
    ∃ t, Exec w invProgram s t (invTime a.n+17) ∧ slice 16 squareEnc w (invert a) t ∧
      t.regs 7 = .inr (success a.A) ∧ Outside s t (lastCell a.n) (3+scratch a.n) := by
  obtain ⟨zero,input,sp⟩ := h
  have n := sp.fits.1
  have room := sp.room
  unfold scratch at room
  have off : lastCell a.n = 3+a.n*a.n := rfl
  obtain ⟨d,start,head,base,src,cols,rows,ptr,mem⟩ :=
    transSetup_spec zero input n n (by change 3+a.n*a.n < _; omega)
  have fit : lastCell a.n+3+a.n*a.n < 2^w := by omega
  obtain ⟨e,write,g,live,frame⟩ := writeHeader_spec (m := a.n) (n := a.n) head base cols rows n n fit
  have move := exec_copy (dst := 6) g.base (by omega : lastCell a.n+3 < 2^w)
  let u := e.set 6 (.inl (lastCell a.n+3))
  have args : Input a.n 3 (lastCell a.n+3) u :=
    ⟨⟨(live 1 (by decide)).trans head.one,(live 2 (by decide)).trans head.len⟩,
      (live 5 (by decide)).trans src,rfl,(live 14 (by decide)).trans rows⟩
  change Outside d e (lastCell a.n) 3 at frame
  have data : Holds u 3 (flat a.A) := fun i =>
    (frame _ (by omega)).trans ((congrFun mem _).trans (input.data i))
  obtain ⟨t,run,out,rest⟩ := inverse_spec sp args data
  have ret : t.regs 16 = .inl (lastCell a.n) :=
    (keeps run 16 (by decide)).trans ((live 16 (by decide)).trans ptr)
  have retHead (i) (hi : i < lastCell a.n+3) : t.mem i = e.mem i := rest _ (.inl hi)
  rw [show invTime a.n+17 = 10+(6+(1+invTime a.n)) by omega]
  refine ⟨_,start.seq (write.seq (move.seq run)),?_,out.flag,?_⟩
  · exact table_result (a := (invert a).table) ret fit.le n n
      ⟨(retHead _ (by omega)).trans g.rows,(retHead _ (by omega)).trans g.cols,
        (retHead _ (by omega)).trans g.len,out.data⟩
  · intro i hi
    exact (rest _ (by omega)).trans ((frame _ (by omega)).trans (congrFun mem _))

theorem inverse_time : Realizes invProgram ready (slice 16 squareEnc) invert
    (fun a => invTime a.n+17) (fun s t => ∃ a : Square, Stored s 0 a.table ∧
      Outside s t (lastCell a.n) (3+scratch a.n)) := by
  intro w a s h
  obtain ⟨t,run,out,_,rest⟩ := compute h
  exact ⟨t,run.within,out,a,h.2.1,rest⟩

theorem inverse_cubic :
    UniformComputableInOLogWord squareEnc squareEnc invert Square.n (fun n => n^3+1) := by
  apply inverse_time.work (k := 8) (c := 94) (by decide) (by decide) (by decide)
  · intro a w hw _
    refine ⟨rfl,table_slice.mp (initial_slice _),le_rfl.trans (Nat.le_add_right _ _),?_⟩
    unfold lastCell scratch
    nlinarith [square_space hw]
  · intro a
    unfold invTime
    have := cubic_terms a.n
    omega

end
end MatrixAlgorithms.Elimination
