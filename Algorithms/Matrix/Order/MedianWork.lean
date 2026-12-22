import Algorithms.Matrix.Order.RowMedian

namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m p q w r : ℕ} {s t : D} {A : Dense.Mat m n}

def medianSetup : Block :=
  .seq Dense.tableHeader <| .seq (.op (.load 19 0)) <| .seq (.op (.store 5 19)) <|
  .seq (.op (.load 2 1)) <| .seq (.op (.copy 7 4)) <|
  .seq (.op (.alu .wordAdd 17 ![5,1])) <| .seq (.op (.alu .wordAdd 4 ![17,19])) (.op (.copy 18 0))

abbrev dst (m n : ℕ) := 3+m*n

theorem medianSetup_spec (zero : s.regs 0 = .inl 0)
    (stored : Dense.Stored s 0 ⟨m,n,A⟩) (fit : dst m n+1+m+4*n+1 < 2^w) :
    ∃ t, Exec w medianSetup s t 12 ∧ Cursor 3 (dst m n+1) m n 0 t ∧
      Holds t 3 (Dense.flat A) ∧ t.mem (dst m n) = .inl m ∧
      (∀ j, j < dst m n → t.mem j = s.mem j) := by
  unfold dst at fit
  obtain ⟨d,start,h,mem⟩ := Dense.header_spec zero stored (by omega : 3+m*n < 2^w)
  have read := exec_read (dst := 19) h.zero ((congrFun mem _).trans stored.rows)
    (Nat.two_pow_pos w) (decide_eq_true (by omega : m < 2^w))
  let u := d.set 19 (.inl m)
  have endPtr : u.regs 5 = .inl (dst m n) := h.next
  have room : dst m n < 2^w := by unfold dst; omega
  have wr := Exec.store (k := w) (x := u) (addr := 5) (src := 19) (a := dst m n)
    (by simp [address,endPtr,room]) (decide_eq_true (by omega : m < 2^w))
  let v := u.write (dst m n) (.inl m)
  have old (j) (hj : j < dst m n) : v.mem j = s.mem j :=
    (Function.update_of_ne hj.ne _ _).trans (congrFun mem j)
  have col : v.mem 1 = .inl n := (old 1 (by unfold dst; omega)).trans stored.cols
  refine ⟨_,start.seq (read.seq (wr.seq <|
    thenDo 4 (exec_read (a := 1) (by exact h.one) col (by omega)
      (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 3 (exec_copy (n := 3) (by exact h.first) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 3+m*n) (v := 1) (by exact h.next) (by exact h.one) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 3+m*n+1) (v := m) rfl rfl (by omega))
      (exec_copy (n := 0) (by exact h.zero) (Nat.two_pow_pos w)))),
    ⟨⟨h.one,rfl⟩,h.zero,rfl,by rw [Nat.mul_zero]; rfl,rfl,rfl,rfl⟩,
    fun i => (old _ (by unfold dst; omega)).trans (stored.data i),Function.update_self ..,old⟩

def batch : Block := .seq medianSetup (.seq loop (.op (.alu .wordSub 17 ![17,1])))

def medianTime (m n : ℕ) := 15+m*(sortTime n+12)
def batchReady : Rep real 24 Dense.Table := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (Dense.tableEnc.encode a) ∧
    dst a.m a.n+1+a.m+4*a.n+1 < 2^w

theorem batch_spec : Realizes batch batchReady (slice 17 vectorEnc)
    (fun a => List.ofFn (medians a.A)) (fun a => medianTime a.m a.n)
    (fun s t => ∃ a, OutputsSlice s.mem 0 (Dense.tableEnc.encode a) ∧
      OutputsSlice t.mem 0 (Dense.tableEnc.encode a)) := by
  rintro w ⟨m,n,A⟩ s ⟨zero,input,fit⟩
  change dst m n+1+m+4*n+1 < 2^w at fit
  obtain ⟨d,init,head,data,len,mem⟩ :=
    medianSetup_spec zero (Dense.table_slice.mp input) fit
  obtain ⟨t,run,out,ht,low⟩ := loop_spec head data (by unfold dst; omega) fit (by unfold dst at fit; omega)
  have last := exec_wordSub (dst := 17) ht.out ht.one (by omega : dst m n+1 < 2^w) (by omega)
  rw [Nat.add_sub_cancel] at last
  refine ⟨_,(init.within.seq (run.seq last.within)).mono (by unfold medianTime; dsimp; omega),
    vector_result (p := dst m n) (x := medians A) rfl (by omega) ((low _ (by omega)).trans len) out,
    _,input,keepSlice input ?_⟩
  intro i hi
  rw [Dense.table_length] at hi
  change i < dst m n at hi
  exact (low _ (by omega)).trans (mem _ (by omega))

def batchSize (a : Dense.Table) := a.m*a.n+a.m+a.n+1

theorem batch_start (a : Dense.Table) (hw : Cslib.WordRAM.logWidth 8 (batchSize a) ≤ w) :
    batchReady w a (initial (Dense.tableEnc.encode a)) := by
  have h := (space_of_width hw).2
  unfold batchSize at h
  exact ⟨rfl,initial_slice _,by unfold dst; omega⟩

theorem median_work : UniformComputableInOLogWord Dense.tableEnc vectorEnc
    (fun a => List.ofFn (medians a.A)) batchSize (fun b => b*(1+Nat.log 2 b)) := by
  apply batch_spec.work (k := 8) (c := 90) (by decide) (by decide) (by decide)
  · exact fun a _ hw _ => batch_start a hw
  intro a
  have le := Nat.mul_le_mul (show a.m*a.n ≤ batchSize a by unfold batchSize; omega)
    (Nat.log_mono_right (b := 2) (show a.n ≤ batchSize a by unfold batchSize; omega))
  have eq : batchSize a = a.m*a.n+a.m+a.n+1 := rfl
  rw [medianTime,sort_bound]
  ring_nf at le ⊢
  omega

end
end MatrixAlgorithms.Tournament
