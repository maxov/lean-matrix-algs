import Algorithms.Laplacian.Resistance.Measure
import Algorithms.Matrix.RowMajor.Fit

/-! A standalone pair query on a supplied solved table. The input consists
of the dense table, the original graph unit and two vertex numbers. A single
store appends the answer in the original units, preserving the whole input. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w : ℕ} {s : D} {u v : Fin n} {G : Graph n m} {Y : Dense.Mat r n}

def queryInput (G : Graph n m) (Y : Dense.Mat r n) (u v : Fin n) : Cells :=
  Dense.tableEnc.encode ⟨r,n,Y⟩ ++ [.inr G.unitWeight,.inl u.val,.inl v.val]

private def loadPair : Block :=
  .seq Dense.tableHeader <| .seq (.op (.load 2 0)) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.copy 13 4)) <| .seq (.op (.load 16 5)) <|
  .seq (loadAt 14 10 5 1) <| .seq (loadAt 15 10 10 1) (.op (.alu .wordAdd 17 ![10,1]))

private theorem loadPair_spec (zero : s.regs 0 = .inl 0)
    (src : OutputsSlice s.mem 0 (queryInput G Y u v))
    (hr : r < 2^w) (hn : n < 2^w) (room : 3+r*n+3 < 2^w) :
    ∃ t, Exec w loadPair s t 14 ∧ Columns n r 3 t ∧ t.regs 14 = .inl u.val ∧
      t.regs 15 = .inl v.val ∧ t.regs 16 = .inr G.unitWeight ∧ t.regs 17 = .inl (3+r*n+3) ∧
      ArrayAt t w 3 (Dense.flat Y) := by
  obtain ⟨table,rest⟩ := MatrixAlgorithms.split (l := Dense.tableEnc.encode ⟨r,n,Y⟩)
    (r := [.inr G.unitWeight,.inl u.val,.inl v.val]) src
  rw [Dense.table_length,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at rest
  have arr := Dense.table_slice.mp table
  obtain ⟨d,run,h,mem⟩ := Dense.header_spec zero arr (by change 3+r*n < 2^w; omega)
  refine ⟨_,run.seq <|
    thenDo 8 (exec_read (a := 0) (v := .inl r) h.zero ((congrFun mem _).trans arr.rows)
      (Nat.two_pow_pos _) (decide_eq_true hr)) <|
    thenDo 7 (exec_read (a := 1) (v := .inl n) (by exact h.one) ((congrFun mem _).trans arr.cols)
      (by omega) (decide_eq_true hn)) <|
    thenDo 6 (exec_copy (n := 3) (by exact h.first) (by omega)) <|
    thenDo 5 (exec_read (a := 3+r*n) (v := .inr G.unitWeight) (by exact h.next)
      ((congrFun mem _).trans rest.1) (by omega) rfl) <|
    thenDo 3 (exec_loadWordAt (a := 3+r*n) (i := 1) (j := u.val)
      (by exact h.next) (by exact h.one) (by omega) (u.isLt.trans hn)
      ((congrFun mem _).trans rest.2.1)) <|
    thenDo 1 (exec_loadWordAt (a := 3+r*n+1) (i := 1) (j := v.val) rfl
      (by exact h.one) (by omega) (v.isLt.trans hn) ((congrFun mem _).trans rest.2.2.1))
      (exec_wordAdd (u := 3+r*n+2) (v := 1) rfl (by exact h.one) room),
    ⟨⟨h.one,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,⟨by omega,?_⟩⟩
  exact fun i => (congrFun mem _).trans (arr.data i)

def queryProgram : Block := .seq loadPair <| .seq queryPair (.op (.store 17 11))

/-- The table width only affects address fit, not the number of steps. -/
theorem query_run (G : Graph n m) (Y : Dense.Mat r n) (u v : Fin n)
    (hw : Cslib.WordRAM.logWidth 8 (n+r+r*n) ≤ w) :
    let input := queryInput G Y u v
    InputFits w input ∧ Writes w queryProgram (initial input) input.length 1 ∧
    ∃ k, ExecutesSlice w (queryProgram.program 17) ⟨0,initial input⟩
      (encReal.encode (estimate Y u v / G.unitWeight)) k ∧ k ≤ 12*r+26 := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have room : 3+r*n+3 < 2^w := by omega
  let s := initial (queryInput G Y u v)
  have len : (queryInput G Y u v).length = 3+r*n+3 := by
    rw [queryInput,List.length_append,Dense.table_length]
    rfl
  have valid : InputFits w (queryInput G Y u v) := by
    refine ⟨by rw [len]; omega,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (Dense.table_fits Y (by omega : r < 2^w) (by omega) (by omega)).2 x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    · rfl
    · exact decide_eq_true (by omega : u.val < 2^w)
    exact decide_eq_true (by omega : v.val < 2^w)
  obtain ⟨d,load,h,a,b,unit,dst,arr⟩ := loadPair_spec (s := s) (G := G) (Y := Y)
    (u := u) (v := v) rfl (initial_slice _) (by omega) (by omega) room
  obtain ⟨t,run,val,k,_⟩ := queryPair_spec G h a b unit (by omega) (by omega) arr
  have ptr := (k 17 (by decide)).trans dst
  have store := Exec.store (k := w) (x := t) (addr := 17) (src := 11) (a := 3+r*n+3)
    (by simp [real,model,address,ptr,room]) (by simp [real,model,admissible,val])
  have out : slice 17 encReal w (estimate Y u v / G.unitWeight)
      (t.write (3+r*n+3) (t.regs 11)) := by
    refine ⟨_,ptr,room,?_,?_,?_⟩
    · exact room
    · simp [OutputsSlice,Data.write,val]
    simp [admissible]
  obtain ⟨j,bound,whole⟩ := load.within.seq (run.seq store.within)
  have pc : queryProgram.size < 2^8 := by decide
  refine ⟨valid,AtOps.seq load.within (WritesIn.read (by decide))
    (AtOps.seq run (WritesIn.read (by decide)) (WritesIn.store (a := 3+r*n+3) ?_ ?_)),_,
    out.halt whole (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)),by omega⟩
  · simp [real,model,address,ptr,room]
  simp [len]

end GraphAlgorithms.Graph.Resistance
