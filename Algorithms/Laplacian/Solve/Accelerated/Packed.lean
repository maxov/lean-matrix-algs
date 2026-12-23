import Algorithms.Laplacian.Solve.Accelerated.Live
import Algorithms.Matrix.RowMajor.Fit
import Algorithms.Matrix.Workspace.Fit

/-! Batch solve from initialized memory through halt. The input concatenates
the graph triples, length-prefixed factor, precision word, and dense table
of right-hand sides. The result reuses the entire table in place. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w d : ℕ} {s : BatchState} {G : Graph n m} {F : Raw n n}
    {B : Dense.Mat r n}

def packedInput (G : Graph n m) (F : Raw n n) (d : ℕ) (B : Dense.Mat r n) :=
  G.cells ++ (Operator.cellsEnc.encode (cells F.ops F.pivot) ++
    .inl d :: Dense.tableEnc.encode ⟨r,n,B⟩)

def packedBase (n m z : ℕ) := endFactor (COO.height m) n z + 1

def packedEnd (n m r z : ℕ) := packedBase n m z + 3 + r*n

private def locatePacked : BatchCode :=
  .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 32)) COO.locate) <|
  .seq (.op (.copy 7 14)) <| .seq (.op (.load 16 7)) <|
  .seq (.op (.alu .wordAdd 23 ![12,16])) <| .seq (.op (.load 16 23)) <|
  .seq (.op (.alu .wordAdd 23 ![23,1])) <| .seq (.op (.alu .wordAdd 21 ![23,1])) <|
  .seq (.op (.alu .wordAdd 21 ![21,1])) <| .seq (.op (.load 2 21)) <|
  .seq (.op (.alu .wordAdd 21 ![21,1])) (.op (.alu .wordAdd 21 ![21,2]))

private theorem locatePacked_spec {z : ℕ} (zero : s.regs 0 = .inl 0)
    (count : s.mem 0 = .inl m) (len : s.mem (COO.height m) = .inl (3*z+n+4))
    (prec : s.mem (endFactor (COO.height m) n z) = .inl d)
    (size : s.mem (packedBase n m z+2) = .inl (r*n))
    (fit : d < 2^w) (room : packedEnd n m r z < 2^w) :
    ∃ t, Exec w locatePacked s t 20 ∧
      Call d (packedBase n m z) (COO.height m) (packedEnd n m r z) t ∧ t.mem = s.mem := by
  let a := endFactor (COO.height m) n z
  let p := packedBase n m z
  have before : COO.width m+(3*z+n+4) = a := rfl
  have next : a+1 = p := rfl
  change p+3+r*n < 2^w at room
  obtain ⟨u,run,h,mem⟩ := COO.locate_spec (s := low s) zero count
    (by omega : COO.width m < 2^w)
  obtain ⟨v,loc,eq,_⟩ := Registers.invoke (x := s) (by decide : 24 ≤ 32) run
  subst u
  change v.mem = s.mem at mem
  have base : COO.height m+1 = COO.width m := rfl
  refine ⟨_,loc.seq <| thenDo 9 (exec_copy h.h (by omega)) <|
    thenDo 8 (exec_read (a := COO.height m) (v := .inl (3*z+n+4)) rfl
      ((congrFun mem _).trans len) (by omega) (decide_eq_true (by omega))) <|
    thenDo 7 (exec_wordAdd (u := COO.width m) (v := 3*z+n+4) (by exact h.w) rfl (by omega)) <|
    thenDo 6 (exec_read (a := a) (v := .inl d) rfl
      ((congrFun mem _).trans prec) (by omega) (decide_eq_true fit)) <|
    thenDo 5 (exec_wordAdd (u := a) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := p) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 2 (exec_read (a := p+2) (v := .inl (r*n)) rfl
      ((congrFun mem _).trans size) (by omega) (decide_eq_true (by omega))) <|
    thenDo 1 (exec_wordAdd (u := p+2) (v := 1) rfl (by exact h.one) (by omega))
      (exec_wordAdd (u := p+3) (v := r*n) rfl rfl room),
    ⟨h.zero,rfl,rfl,rfl,rfl⟩,mem⟩

def packed : BatchCode := .seq locatePacked live

def packedWidth (n m r z d : ℕ) := Cslib.WordRAM.logWidth 8 (n+m+r+r*n+z+d+2)

theorem packed_fits (hw : packedWidth n m r F.ops.length d ≤ w) :
    InputFits w (packedInput G F d B) := by
  have cap := (space_of_width hw).2
  have hn : n < 2^w := by omega
  rw [packedInput,Operator.cells_encode,cells_length]
  constructor
  · rw [List.length_append,Graph.cells_length,List.length_append,List.length_cons,
      cells_length,List.length_cons,Dense.table_length]
    dsimp
    omega
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact Workspace.triples_valid G.coords hn hn (by omega) x h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact decide_eq_true (by omega)
    rcases List.mem_append.mp h with mat | vec
    · exact Workspace.triples_valid (entries F.ops) hn hn (by omega) x mat
    rw [vector_cells] at vec
    rcases List.mem_cons.mp vec with rfl | vec
    · exact decide_eq_true hn
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp vec
    rfl
  rcases List.mem_cons.mp h with rfl | h
  · exact decide_eq_true (by omega)
  exact (Dense.table_fits B (by omega : r < 2^w) hn (by omega)).2 x h

/-- The same 32-register program accepts arbitrary numbers of rows,
vertices, edges, stored edits and requested bits. The space estimate
covers intermediate states of the assembled program, including a
partly executed Chebyshev solve. -/
theorem packed_run (G : Graph n m) (F : Raw n n) (d : ℕ) (B : Dense.Mat r n)
    (hw : packedWidth n m r F.ops.length d ≤ w) :
    let input := packedInput G F d B
    let start := State.initList (M := real) (r := 32) (.inl 0) input
    let out := applyRows G F (iterations d) B
    InputFits w input ∧
    (∃ j, ExecutesSlice w (packed.program 23) start (Dense.tableEnc.encode ⟨r,n,out⟩) j ∧
      j ≤ tableCost n m r F.ops.length d+21) ∧
    ∀ fuel, Clock.Space w (packed.program 23) fuel start (20+tablePeak n m r F.ops.length d) := by
  have cap := (space_of_width hw).2
  have wide : 16 ≤ w := by
    apply le_trans _ hw
    have le := Nat.log_mono_right (b := 2)
      (show 2 ≤ n+m+r+r*n+F.ops.length+d+2 by omega)
    rw [show Nat.log 2 2 = 1 by decide] at le
    unfold packedWidth Cslib.WordRAM.logWidth
    omega
  have pc : packed.size < 2^w :=
    (show packed.size < 2^16 by decide).trans_le (Nat.pow_le_pow_right (by decide) wide)
  let q := COO.height m
  let a := endFactor q n F.ops.length
  let p := packedBase n m F.ops.length
  let u := packedEnd n m r F.ops.length
  have room : Room n m r d p q u w F.ops.length := by
    simp only [u,p,q,packedEnd,packedBase,endFactor,COO.height,COO.weights,COO.columns]
    exact ⟨by omega,by unfold endFactor; omega,.inl (by unfold endFactor; omega),le_rfl,by omega,by omega,by omega⟩
  let s := (State.initList (M := real) (r := 32) (.inl 0) (packedInput G F d B)).data
  have data : OutputsSlice s.mem 0 (packedInput G F d B) :=
    State.outputsSlice_initList (M := real) (r := 32) (.inl 0) _ rfl
  obtain ⟨graph,rest⟩ := splitCells (l := G.cells) (t :=
    Operator.cellsEnc.encode (cells F.ops F.pivot) ++ .inl d :: Dense.tableEnc.encode ⟨r,n,B⟩) data
  rw [Graph.cells,COO.triples_length,zero_add] at rest
  obtain ⟨fact,tail⟩ := splitCells rest
  have num := (COO.unpack_arrays (s := low s) (A := G.coords) graph).1
  have len : s.mem q = .inl (3*F.ops.length+n+4) := by
    rw [Operator.cells_encode,cells_length,outputsSlice_cons] at fact
    exact fact.1
  rw [Operator.cells_encode,List.length_cons,cells_length,
    show COO.height m + (3*F.ops.length+n+4+1) = a by unfold a endFactor q; omega,
    outputsSlice_cons] at tail
  have table : Dense.Stored (low s) p ⟨r,n,B⟩ := Dense.table_slice.mp tail.2
  have fit := room.space
  obtain ⟨v,loc,h,mem⟩ := locatePacked_spec (s := s) (n := n) (r := r) rfl num len
    tail.1 table.len (by omega : d < 2^w) (by change u < 2^w; omega)
  have mat : Dense.Stored (low v) p ⟨r,n,B⟩ :=
    Dense.table_slice.mp (show OutputsSlice v.mem _ _ from mem.symm ▸ tail.2)
  obtain ⟨t,j,le,run,peak,_,ret,out,_⟩ := live_spec (G := G) (F := F) h
    (mem.symm ▸ graph) (mem.symm ▸ fact) mat room
  have result : slice 23 Dense.tableEnc w ⟨r,n,applyRows G F (iterations d) B⟩ t :=
    Dense.table_result (s := low t) (ret := 23) ret
      ((room.table.trans (by omega : u ≤ 2^w))) room.rows (by change n < 2^w; omega) out
  have full : Exec w packed s t (20+j) := loc.seq run
  exact ⟨packed_fits hw,⟨20+j+1,result.halt full pc,by omega⟩,
    (Clock.Local.seq loc peak).finish full 23 (fun i hi => decide_eq_true (hi.trans_lt pc))
      (by rw [ret]; exact decide_eq_true (lt_of_lt_of_le (show p < u from by
        have := room.table; omega) (by omega : u ≤ 2^w)))⟩

/-- All right-hand sides share the same spectral hypothesis. No failure
probability is charged per row. -/
theorem packed_accurate {z : Store (n+1)} (h : Incidence.Machine.Represents z F)
    (ok : Spectral G (1/2) z) (d : ℕ) (B : Dense.Mat r n)
    (hw : packedWidth n m r F.ops.length d ≤ w) :
    ∃ (A : Dense.Mat r n) (j : ℕ), ExecutesSlice w (packed.program 23)
      (.initList (.inl 0) (packedInput G F d B)) (Dense.tableEnc.encode ⟨r,n,A⟩) j ∧
      j ≤ tableCost n m r z.draws d+21 ∧ ∀ i, G.Relative (B i) (A i) ((1/2)^d) := by
  obtain ⟨j,run,le⟩ := (packed_run G F d B hw).2.1
  rw [applyRows_eq h] at run
  exact ⟨_,j,run,le.trans (Nat.add_le_add_right (tableCost_mono h.length) _),
    fun i => accurate ok d (B i)⟩

end GraphAlgorithms.Elim.Accelerated
