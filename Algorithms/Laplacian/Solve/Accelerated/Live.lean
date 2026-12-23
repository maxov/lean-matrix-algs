import Algorithms.Laplacian.Solve.Accelerated.Table

/-! A counted Chebyshev solve on an existing row-major table. The packed
factor uses the same length prefix and doubled diagonal as the elimination
builder. Either ordering of the table and the packed factor is allowed. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w d p q u : ℕ} {s : BatchState} {G : Graph n m} {F : Raw n n}
    {B : Dense.Mat r n}

def endFactor (q n z : ℕ) := q+1+(3*z+n+4)

structure Room (n m r d p q u w z : ℕ) : Prop where
  graph : 3*m+3 ≤ p
  factor : endFactor q n z ≤ u
  gap : endFactor q n z ≤ p ∨ p+3+r*n ≤ q
  table : p+3+r*n ≤ u
  space : u+1+4*n < 2^w
  rows : r < 2^w
  bits : 9*(d+1)+16 < 2^w

structure Call (d p q u : ℕ) (s : BatchState) : Prop where
  zero : s.regs 0 = .inl 0
  factor : s.regs 7 = .inl q
  precision : s.regs 16 = .inl d
  free : s.regs 21 = .inl u
  table : s.regs 23 = .inl p

private def schedule : BatchCode :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.alu .wordAdd 16 ![16,1])) <|
  .seq (.op (.const 2 (.word 9))) <| .seq (.op (.alu .wordMul 16 ![16,2])) <|
  .seq (.op (.const 2 (.word 16))) <| .seq (.op (.alu .wordAdd 16 ![16,2])) <|
  .seq (.op (.const 2 (.word 17))) (.op (.alu .wordDiv 16 ![16,2]))

private theorem schedule_spec (prec : s.regs 16 = .inl d) (fit : 9*(d+1)+16 < 2^w) :
    ∃ t, Exec w schedule s t 8 ∧ t.regs 1 = .inl 1 ∧
      t.regs 16 = .inl (iterations d) ∧ t.mem = s.mem := by
  refine ⟨_,thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_wordAdd (u := d) (v := 1) (by exact prec) rfl (by omega)) <|
    thenDo 5 (exec_word (by omega : 9 < 2^w)) <|
    thenDo 4 (exec_wordMul (i := d+1) (j := 9) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 3 (exec_word (by omega : 16 < 2^w)) <|
    thenDo 2 (exec_wordAdd (u := (d+1)*9) (v := 16) rfl rfl (by omega)) <|
    thenDo 1 (exec_word (by omega : 17 < 2^w))
      (exec_wordDiv (i := (d+1)*9+16) (j := 17) rfl rfl (by omega) (by omega) (by decide)),
    rfl,?_,rfl⟩
  rw [iterations,Nat.mul_comm 9]
  rfl

private def enter : BatchCode :=
  .seq schedule <| .seq (.op (.copy 29 23)) <| .seq (.op (.load 30 23)) <|
  .seq (.op (.const 31 (.word 0))) <| .seq (.op (.copy 18 0)) <|
  .seq (.op (.alu .wordAdd 19 ![7,1])) <| .seq (.op (.alu .wordAdd 20 ![23,1])) <|
  .seq (.op (.load 14 20)) <| .seq (.op (.alu .wordAdd 20 ![20,1]))
    (.op (.alu .wordAdd 20 ![20,1]))

private theorem enter_spec {z : ℕ} (call : Call d p q u s)
    (table : Dense.Stored (low s) p ⟨r,n,B⟩) (space : Room n m r d p q u w z) :
    ∃ t, Exec w enter s t 17 ∧ AtRow n (iterations d) (q+1) p u r 0 t ∧ t.mem = s.mem := by
  obtain ⟨a,run,one,count,mem⟩ := schedule_spec call.precision space.bits
  have base := (Frame.saved run.within 23 (by decide)).trans call.table
  have zero := (Frame.saved run.within 0 (by decide)).trans call.zero
  have factor := (Frame.saved run.within 7 (by decide)).trans call.factor
  have free := (Frame.saved run.within 21 (by decide)).trans call.free
  have cap := space.space
  have rows := space.table
  have len := space.factor
  unfold endFactor at len
  refine ⟨_,run.seq <| thenDo 8 (exec_copy base (by omega)) <|
    thenDo 7 (exec_read (a := p) (v := .inl r) (by exact base)
      ((congrFun mem _).trans table.rows) (by omega) (decide_eq_true space.rows)) <|
    thenDo 6 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 5 (exec_copy (n := 0) (by exact zero) (Nat.two_pow_pos w)) <|
    thenDo 4 (exec_wordAdd (u := q) (v := 1) (by exact factor) (by exact one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p) (v := 1) (by exact base) (by exact one) (by omega)) <|
    thenDo 2 (exec_read (a := p+1) (v := .inl n) rfl
      ((congrFun mem _).trans table.cols) (by omega) (decide_eq_true (by omega))) <|
    thenDo 1 (exec_wordAdd (u := p+1) (v := 1) rfl (by exact one) (by omega))
      (exec_wordAdd (u := p+2) (v := 1) rfl (by exact one) (by omega)),
    ⟨⟨⟨zero,one,rfl⟩,count,rfl,rfl,?_,free⟩,rfl,rfl,rfl⟩,mem⟩
  rw [zero_mul,add_zero]
  rfl

def live : BatchCode := .seq enter <| .seq solveRows (.op (.copy 23 29))

def tableCost (n m r z d : ℕ) := r*(rowCost n m z (iterations d)+3)+20

def tablePeak (n m r z d : ℕ) := 17+(rowsPeak n m r z (iterations d)+1)

theorem tableCost_mono {a b : ℕ} (le : a ≤ b) :
    tableCost n m r a d ≤ tableCost n m r b d := by
  unfold tableCost rowCost passCost
  gcongr

/-- The only changes visible after the call are the table entries and a
trailing workspace. Register 23 again points at the dense table. -/
theorem live_spec (call : Call d p q u s)
    (graph : OutputsSlice s.mem 0 G.cells)
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (cells F.ops F.pivot)))
    (table : Dense.Stored (low s) p ⟨r,n,B⟩) (space : Room n m r d p q u w F.ops.length) :
    let Y := applyRows G F (iterations d) B
    ∃ t j, j ≤ tableCost n m r F.ops.length d ∧ Exec w live s t j ∧
      Clock.Local w live s j (tablePeak n m r F.ops.length d) ∧
      t.regs 0 = .inl 0 ∧ t.regs 23 = .inl p ∧ Dense.Stored (low t) p ⟨r,n,Y⟩ ∧
      ∀ j, (j < p+3 ∨ p+3+r*n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨a,init,h,mem⟩ := enter_spec call table space
  rw [Operator.cells_encode,outputsSlice_cons] at factor
  have fit : iterations d < 2^w := (Nat.div_le_self ..).trans_lt space.bits
  have data : Dense.Stored (low a) p ⟨r,n,B⟩ := by
    rw [← Dense.table_slice]
    exact show OutputsSlice a.mem _ _ from mem.symm ▸ Dense.table_slice.mpr table
  obtain ⟨t,j,le,run,peak,pos,values,frame⟩ := solveRows_spec (s := a) (G := G) (F := F) h
    (mem.symm ▸ graph) (mem.symm ▸ factor.2) data
    (by rw [Graph.cells_length]; exact space.graph)
    (by rw [cells_length]; exact space.factor)
    (by rw [cells_length]; exact space.gap.imp_right (fun h => h.trans (Nat.le_succ _)))
    space.table space.space fit space.rows
  have bound : p < 2^w := by have := space.table; have := space.space; omega
  have ret := exec_copy (dst := 23) pos.base bound
  exact ⟨_,17+(j+1),by unfold tableCost; omega,init.seq (run.seq ret),
    Clock.Local.seq init (peak.append _ 1),
    pos.loc.zero,rfl,⟨values.rows,values.cols,values.len,values.data⟩,
    fun j a b => (frame j a b).trans (congrFun mem _)⟩

def queries (G : Graph n m) (z : Store (n+1)) (d : ℕ) (B : Dense.Mat r n) : Dense.Mat r n :=
  Matrix.of fun i => query G z d (B i)

theorem applyRows_eq {z : Store (n+1)} (h : Incidence.Machine.Represents z F)
    (G : Graph n m) (d : ℕ) (B : Dense.Mat r n) :
    applyRows G F (iterations d) B = queries G z d B := by
  ext i j
  exact congrFun (applyFactor_eq h G d (B i)) j

/-- A successful elimination emits a length-prefixed factor. Even on a
spectrally bad draw, querying it implements the finite-law continuation
exactly. The cost is bounded using the draw count from the builder. -/
theorem live_represented {z : Store (n+1)} (h : Incidence.Machine.Represents z F)
    (call : Call d p q u s) (graph : OutputsSlice s.mem 0 G.cells)
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (cells F.ops F.pivot)))
    (table : Dense.Stored (low s) p ⟨r,n,B⟩) (space : Room n m r d p q u w F.ops.length) :
    ∃ t, ExecWithin w live s t (tableCost n m r z.draws d) ∧
      t.regs 0 = .inl 0 ∧ t.regs 23 = .inl p ∧
      Dense.Stored (low t) p ⟨r,n,queries G z d B⟩ ∧
      ∀ j, (j < p+3 ∨ p+3+r*n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨t,j,le,run,_,zero,ret,out,rest⟩ := live_spec call graph factor table space
  rw [applyRows_eq h] at out
  exact ⟨_,⟨j,le.trans (tableCost_mono h.length),run⟩,zero,ret,out,rest⟩

end GraphAlgorithms.Elim.Accelerated
