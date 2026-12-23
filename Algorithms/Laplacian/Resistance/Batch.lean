import Algorithms.Laplacian.Resistance.Rows
import Algorithms.Matrix.RowMajor.Output

/-! Assemble the graph preprocessor with a row-major sign tape. The tape
starts just after the coefficient vector, and the returned dense table
starts just after the tape. All pointers and lengths are computed on the RAM. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w : ℕ} {G : Graph n m} {ε W : ℝ} {s : D} {σ : Fin r → Fin m → Bool}

def batchEnc := encProd Edges.unitEnc encWord

def batchInput (G : Graph n m) (ε : ℝ) (r : ℕ) :=
  batchEnc.encode ((⟨n,m,G⟩,ε),r)

theorem batch_length (G : Graph n m) (ε : ℝ) (r : ℕ) :
    (batchInput G ε r).length = COO.width m+2 := by
  change (Edges.unitEnc.encode (⟨n,m,G⟩,ε) ++ [Sum.inl (β := ℝ) r]).length = _
  rw [List.length_append, unit_length]
  rfl

def tapeBase (m : ℕ) := COO.width m+2+m

def batchBase (m r : ℕ) := tapeBase m+r*m

def batchEnd (n m r : ℕ) := batchBase m r+3+r*n

def batchCost (n m r : ℕ) (W ε : ℝ) :=
  prepareCost m W ε + r*(4*n+36*m+36) + 43

private def readRows : Block :=
  .seq COO.locate <| .seq (.op (.alu .wordAdd 12 ![12,1])) (.op (.load 22 12))

private theorem readRows_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (batchInput G ε r)) (len : r < 2^w)
    (fit : COO.width m+1 < 2^w) :
    ∃ t, Exec w readRows s t 12 ∧ t.regs 0 = .inl 0 ∧ t.regs 22 = .inl r ∧
      OutputsSlice t.mem 0 (Edges.unitEnc.encode (⟨n,m,G⟩,ε)) ∧ t.mem = s.mem := by
  obtain ⟨input,count⟩ := MatrixAlgorithms.split (l := Edges.unitEnc.encode (⟨n,m,G⟩,ε))
    (r := [Sum.inl (β := ℝ) r]) data
  rw [unit_length,zero_add,outputsSlice_cons] at count
  have lenCell : s.mem 0 = .inl m := by
    obtain ⟨graph,_⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G⟩)
      (r := [Sum.inr (α := ℕ) ε]) input
    obtain ⟨mat,_⟩ := MatrixAlgorithms.split (l := G.cells) (r := [.inl n]) graph
    exact (COO.unpack_arrays (A := G.coords) mat).1
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero lenCell (by omega : COO.width m < 2^w)
  exact ⟨_,run.seq <| thenDo 1 (exec_wordAdd h.w h.one fit)
    (exec_read (a := COO.width m+1) rfl ((congrFun mem _).trans count.1) fit (decide_eq_true len)),
    h.zero,rfl,show OutputsSlice d.mem _ _ from mem.symm ▸ input,mem⟩

private def layout : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <| .seq (.op (.copy 18 14)) <|
  .seq (.op (.copy 19 2)) <| .seq (.op (.alu .wordAdd 20 ![12,1])) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) <| .seq (.op (.alu .wordAdd 20 ![20,2])) <|
  .seq (.op (.alu .wordMul 4 ![22,2])) <| .seq (.op (.alu .wordAdd 4 ![20,4])) <|
  .seq (.op (.copy 23 4)) <| .seq (.op (.copy 13 22)) <|
  .seq (.op (.alu .wordMul 2 ![22,14])) (.op (.const 17 (.word 0)))

private structure Layout (n m r : ℕ) (s : D) : Prop extends Bounds s (r*n) where
  zero : s.regs 0 = .inl 0
  start : s.regs 4 = .inl (batchBase m r)
  rows : s.regs 13 = .inl r
  cols : s.regs 14 = .inl n
  index : s.regs 17 = .inl 0
  vertices : s.regs 18 = .inl n
  edges : s.regs 19 = .inl m
  tape : s.regs 20 = .inl (tapeBase m)
  count : s.regs 22 = .inl r
  ret : s.regs 23 = .inl (batchBase m r)

private theorem layout_spec (zero : s.regs 0 = .inl 0) (count : s.regs 22 = .inl r)
    (data : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (len : r < 2^w) (hn : n < 2^w) (room : batchEnd n m r < 2^w) :
    ∃ t, Exec w layout s t 22 ∧ Layout n m r t ∧ t.mem = s.mem := by
  obtain ⟨head,num,_,_⟩ := unpack_prepared data
  unfold batchEnd batchBase tapeBase at room
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero head (by omega : COO.width m < 2^w)
  have read := exec_read (dst := 14) h.h ((congrFun mem _).trans num)
    (by unfold COO.width at room; omega : COO.height m < 2^w) (decide_eq_true hn)
  have rows := (Frame.saved run.within 22 (by decide)).trans count
  refine ⟨_,run.seq <| read.seq <|
    thenDo 10 (exec_copy (n := n) rfl hn) <|
    thenDo 9 (exec_copy (n := m) (by exact h.len) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := COO.width m) (v := 1) (by exact h.w) (by exact h.one) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := COO.width m+1) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := COO.width m+2) (v := m) rfl (by exact h.len) (by omega)) <|
    thenDo 5 (exec_wordMul (i := r) (j := m) (by exact rows) (by exact h.len)
      len (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := tapeBase m) (v := r*m) rfl rfl (by unfold tapeBase; omega)) <|
    thenDo 3 (exec_copy (n := batchBase m r) rfl (by unfold batchBase tapeBase; omega)) <|
    thenDo 2 (exec_copy (n := r) (by exact rows) len) <|
    thenDo 1 (exec_wordMul (i := r) (j := n) (by exact rows) rfl len hn (by omega))
      (exec_word (Nat.two_pow_pos w)),
    ⟨⟨h.one,rfl⟩,h.zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rows,rfl⟩,mem⟩

def buildRows : Block :=
  .seq layout <| .seq Dense.writeHeader <|
    .seq (.op (.copy 21 4)) demandRows

def buildRowsCost (n m r : ℕ) := r*(4*n+36*m+36) + 31

def batch : Block := .seq readRows <| .seq prepare buildRows

def batchResult (G : Graph n m) (ε : ℝ) (σ : Fin r → Fin m → Bool) : Dense.Table :=
  ⟨r,n,demands G ε σ⟩

/-- Write the demand matrix when normalization has already run. -/
theorem buildRows_spec (zero : s.regs 0 = .inl 0) (count : s.regs 22 = .inl r)
    (input : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (tape : ∀ i : Fin r, BitRow s (tapeBase m+i.val*m) (σ i))
    (len : r < 2^w) (hn : n < 2^w) (room : batchEnd n m r < 2^w) :
    ∃ t, ExecWithin w buildRows s t (buildRowsCost n m r) ∧
      WritesIn w buildRows s (Set.Iio (batchEnd n m r)) ∧
      slice 23 Dense.tableEnc w (batchResult G ε σ) t ∧
      t.regs 23 = .inl (batchBase m r) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (preparedEnc.encode (prepared G ε)) := by
  obtain ⟨c,position,h,mem⟩ := layout_spec zero count input len hn room
  obtain ⟨d,header,out,k,rest⟩ := Dense.writeHeader_spec h.toBounds h.start h.rows h.cols len hn room
  have headerStores := Dense.writeHeader_writes h.toBounds h.start h.rows h.cols len hn room
  have copy := exec_copy (dst := 21) out.base
    (by unfold batchEnd at room; omega : batchBase m r+3 < 2^w)
  let f := d.set 21 (.inl (batchBase m r+3))
  have cur : Cursor n m r (tapeBase m) (batchBase m r+3) 0 f := by
    refine ⟨(k 0 (by decide)).trans h.zero,(k 17 (by decide)).trans h.index,
      (k 18 (by decide)).trans h.vertices,(k 19 (by decide)).trans h.edges,?_,?_,
      (k 22 (by decide)).trans h.count⟩
    · rw [zero_mul,add_zero]
      exact (k 20 (by decide)).trans h.tape
    rw [zero_mul,add_zero]
    rfl
  have retained (j) (hj : j < batchBase m r) : f.mem j = s.mem j :=
    (rest _ (.inl hj)).trans (congrFun mem _)
  have bytes : OutputsSlice f.mem 0 (preparedEnc.encode (prepared G ε)) := by
    apply Record.keepSlice input
    intro j _ hj
    rw [prepared_length,zero_add] at hj
    exact retained j (by unfold batchBase tapeBase; omega)
  have bits (i : Fin r) : BitRow f (tapeBase m+i.val*m) (σ i) := by
    intro e
    have high := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at high
    exact (retained _ (by unfold batchBase; omega)).trans (tape i e)
  obtain ⟨t,scan,stores,entries,final,preserved⟩ := demandRows_spec cur bytes bits len le_rfl
    (by unfold batchBase; omega) room
  have head (j) (hj : batchBase m r ≤ j) (hu : j < batchBase m r+3) :
      t.mem j = d.mem j := (WritesIn.frame stores scan).2 j (by
    simp only [Set.mem_union,Set.mem_Ico]
    unfold batchBase at hj
    omega)
  have ret : t.regs 23 = .inl (batchBase m r) :=
    (Frame.saved scan 23 (by decide)).trans ((k 23 (by decide)).trans h.ret)
  have result : Dense.Stored t (batchBase m r) (batchResult G ε σ) :=
    ⟨(head _ le_rfl (by omega)).trans out.rows,(head _ (by omega) (by omega)).trans out.cols,
     (head _ (by omega) (by omega)).trans out.len,entries.cell⟩
  refine ⟨_,(position.within.seq (header.within.seq (copy.within.seq scan))).mono
    (by unfold buildRowsCost; omega),?_,Dense.table_result ret room.le len hn result,
    ret,final.zero,preserved⟩
  refine AtOps.seq position.within (WritesIn.read (by decide)) <|
    AtOps.seq header.within (WritesIn.mono headerStores ?_) <|
    AtOps.seq copy.within (WritesIn.read rfl) (WritesIn.mono stores ?_)
  all_goals
    intro j hj
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio, batchEnd, batchBase, tapeBase,
      COO.width, COO.height] at hj ⊢
    omega

/-- The consumer uses a deterministic prefix, arbitrary contents in the gap
left for preprocessing and a contiguous bit tape. All steps except the final
halt are included. The normalized graph is still readable on return. -/
theorem batch_spec (he : 0 < ε) (ratio : ∀ e, G.weight e ≤ W * G.unitWeight)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (batchInput G ε r))
    (tape : ∀ i : Fin r, BitRow s (tapeBase m+i.val*m) (σ i))
    (len : r < 2^w) (hn : n < 2^w) (room : batchEnd n m r < 2^w) :
    ∃ t, ExecWithin w batch s t (batchCost n m r W ε) ∧
      WritesIn w batch s (Set.Iio (batchEnd n m r)) ∧
      slice 23 Dense.tableEnc w (batchResult G ε σ) t ∧
      t.regs 23 = .inl (batchBase m r) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (preparedEnc.encode (prepared G ε)) := by
  have capacity := room
  unfold batchEnd batchBase tapeBase at capacity
  obtain ⟨a,read,z,count,src,same⟩ := readRows_spec zero data len (by omega)
  obtain ⟨b,prep,⟨p,addr,_,_,input,_⟩,zero',prepStores,unchanged⟩ :=
    prepare_spec he ratio z src hn (by omega)
  rw [zero', Sum.inl.injEq] at addr
  subst p
  have bits (i : Fin r) : BitRow b (tapeBase m+i.val*m) (σ i) := by
    intro e
    refine (unchanged _ (.inr ?_)).trans ((congrFun same _).trans (tape i e))
    unfold tapeBase COO.width COO.height
    omega
  obtain ⟨t,run,writes,out⟩ := buildRows_spec zero' ((Frame.saved prep 22 (by decide)).trans count)
    input bits len hn room
  refine ⟨t,(read.within.seq (prep.seq run)).mono (by unfold batchCost buildRowsCost; omega),
    AtOps.seq read.within (WritesIn.read (by decide))
      (AtOps.seq prep (WritesIn.mono prepStores ?_) writes),out⟩
  intro j hj
  simp only [Set.mem_Ico,Set.mem_Iio,batchEnd,batchBase,tapeBase,COO.width,COO.height] at hj ⊢
  omega

end GraphAlgorithms.Graph.Resistance
