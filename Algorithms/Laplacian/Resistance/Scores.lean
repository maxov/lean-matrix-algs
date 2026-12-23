import Algorithms.Graph.Incidence.Unit
import Algorithms.Laplacian.Resistance.Measure
import Algorithms.Matrix.RowMajor.Fit
import Computation.RAM.AccessFrame

/-! Evaluate leverage estimates from an arbitrary row-major potential table.
The graph and the potential table remain resident. One pass over the edges
produces the entire vector of unnormalized sampling scores. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r p q w : ℕ} {s : D} {G : Graph n m} {Y : Dense.Mat r n}

private structure Args (n m r p q : ℕ) (s : D) : Prop extends Columns n r p s where
  src : s.regs 7 = .inl 1
  dst : s.regs 5 = .inl (COO.columns m)
  weight : s.regs 6 = .inl (COO.weights m)
  edges : s.regs 18 = .inl m
  dest : s.regs 19 = .inl q

private def readEdge : Block :=
  .seq (loadAt 14 10 7 17) <| .seq (loadAt 15 10 5 17) <|
  .seq measure <| .seq (loadAt 8 10 6 17) (.op (.alu .mul 8 ![8,11]))

private theorem readEdge_spec (h : Args n m r p q s)
    (edges : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (table : ArrayAt s w p (Dense.flat Y)) (hn : n < 2^w) (hr : r < 2^w)
    (fit : COO.height m < 2^w) (e : Fin m) (idx : s.regs 17 = .inl e.val) :
    ∃ t, ExecWithin w readEdge s t (12*r+16) ∧
      t.regs 8 = .inr (G.weight e * estimate Y (G.src e) (G.dst e)) := by
  have cap := fit
  unfold COO.height COO.weights COO.columns at cap
  have left := exec_loadWordAt (dst := 14) (tmp := 10) h.src idx
    (by omega : 1+e.val < 2^w) ((G.src e).isLt.trans hn) (edges.row e)
  let d := (s.set 10 (.inl (1+e.val))).set 14 (.inl (G.src e).val)
  have right := exec_loadWordAt (s := d) (dst := 15) (tmp := 10) (base := 5) (index := 17)
    (a := COO.columns m) (i := e.val) h.dst idx
    (by unfold COO.columns; omega : COO.columns m+e.val < 2^w) ((G.dst e).isLt.trans hn) (edges.col e)
  let f := (d.set 10 (.inl (COO.columns m+e.val))).set 15 (.inl (G.dst e).val)
  obtain ⟨t,run,value,k,mem⟩ := measure_spec (s := f) (p := p) (Y := Y)
    (u := G.src e) (v := G.dst e) ⟨⟨h.one,h.len⟩,h.vertices,h.base⟩ rfl rfl hn hr
    ⟨table.fit,table.cell⟩
  have load := exec_loadFieldAt (dst := 8) (tmp := 10)
    ((k 6 (by decide)).trans h.weight) ((k 17 (by decide)).trans idx)
    (by unfold COO.height at fit; omega : COO.weights m+e.val < 2^w)
    ((congrFun mem _).trans (edges.weight e))
  have mul : Exec (M := real) w (.op (.alu .mul 8 ![8,11]))
      ((t.set 10 (.inl (COO.weights m+e.val))).set 8 (.inr (G.weight e))) _ 1 :=
    exec_mul (x := G.weight e) (y := estimate Y (G.src e) (G.dst e)) rfl value
  exact ⟨_,(left.within.seq (right.within.seq (run.seq (load.seq mul).within))).mono
    (by omega),rfl⟩

private def emit : Block :=
  .seq readEdge <| .seq (storeAt 8 10 19 17) (.op (.alu .wordAdd 17 ![17,1]))

private def sweep : Block :=
  .seq (.op (.const 17 (.word 0))) (.loop (belowLength 17 18) emit)

private theorem sweep_spec (h : Args n m r p q s)
    (edges : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (table : ArrayAt s w p (Dense.flat Y)) (hn : n < 2^w) (hr : r < 2^w)
    (gap : COO.height m ≤ p) (sep : p+r*n ≤ q) (room : q+m < 2^w) :
    ∃ t, ExecWithin w sweep s t (m*(12*r+21)+3) ∧ Writes w sweep s q m ∧
      Holds t q (fun e => G.weight e * estimate Y (G.src e) (G.dst e)) := by
  let x := fun e => G.weight e * estimate Y (G.src e) (G.dst e)
  let I (i : ℕ) (d : D) := Args n m r p q d ∧ d.regs 17 = .inl i ∧
    (∀ e : Fin m, e.val < i → d.mem (q+e.val) = .inr (x e)) ∧ Outside s d q i
  have start : I 0 (s.set 17 (.inl 0)) :=
    ⟨⟨⟨⟨h.one,h.len⟩,h.vertices,h.base⟩,h.src,h.dst,h.weight,h.edges,h.dest⟩,
      rfl,fun _ hi => by omega,fun _ _ => rfl⟩
  have step (i : ℕ) (d : D) (st : I i d) (hi : i < m) :
      ∃ u, ExecWithin w emit d u (12*r+19) ∧ Writes w emit d q m ∧ I (i+1) u := by
    let e := (⟨i,hi⟩ : Fin m)
    obtain ⟨a,idx,done,rest⟩ := st
    have mat := edges.keep rest
      (by unfold COO.height COO.weights COO.columns at gap; omega)
      (by unfold COO.height COO.weights at gap; omega) (by unfold COO.height at gap; omega)
    have arr : ArrayAt d w p (Dense.flat Y) :=
      ⟨table.fit,fun j => (rest _ (.inl (by omega))).trans (table.cell j)⟩
    obtain ⟨t,read,value⟩ := readEdge_spec a mat arr hn hr (by omega) e idx
    have src := (Frame.saved read 19 (by decide)).trans a.dest
    have index := (Frame.saved read 17 (by decide)).trans idx
    have one := (Frame.saved read 1 (by decide)).trans a.one
    have store := exec_storeFieldAt (tmp := 10) src index (by omega : q+i < 2^w)
      (by decide : (8 : Reg) ≠ 10) value
    let f := (t.set 10 (.inl (q+i))).write (q+i) (.inr (x e))
    have inc := exec_wordAdd (x := f) (a := 17) (b := 1) (dst := 17) (u := i) (v := 1)
      index one (by omega : i+1 < 2^w)
    have run : ExecWithin w emit d (f.set 17 (.inl (i+1))) (12*r+19) :=
      read.seq (store.seq inc).within
    have mem := (WritesIn.frame (W := ∅) (p := readEdge) (WritesIn.read (by decide)) read).2
    refine ⟨_,run,AtOps.seq read (WritesIn.read (by decide))
      (AtOps.seq store.within (writesAt src index (by omega) (by simp [hi])) (WritesIn.read rfl)),
      ⟨⟨⟨(Frame.saved run 1 (by decide)).trans a.one,(Frame.saved run 2 (by decide)).trans a.len⟩,
        (Frame.saved run 12 (by decide)).trans a.vertices,(Frame.saved run 13 (by decide)).trans a.base⟩,
        (Frame.saved run 7 (by decide)).trans a.src,(Frame.saved run 5 (by decide)).trans a.dst,
        (Frame.saved run 6 (by decide)).trans a.weight,(Frame.saved run 18 (by decide)).trans a.edges,
        (Frame.saved run 19 (by decide)).trans a.dest⟩,rfl,?_,?_⟩
    · intro j hj
      by_cases eq : j = e
      · subst j
        exact Function.update_self ..
      have ne : j.val ≠ i := fun h => eq (Fin.ext h)
      exact (Function.update_of_ne (by omega : q+j.val ≠ q+i) _ _).trans
        ((mem _ (by simp)).trans (done j (by omega)))
    intro j hj
    exact (Function.update_of_ne (by omega : j ≠ q+i) _ _).trans
      ((mem _ (by simp)).trans (rest j (by omega)))
  obtain ⟨t,loop,wr,_,_,out,_⟩ := scanWithWrites 17 18 (by omega : m < 2^w) I
    (fun _ _ h => ⟨h.2.1,h.1.edges⟩) start step
  have init := exec_word (s := s) (dst := 17) (Nat.two_pow_pos w)
  exact ⟨_,(init.within.seq loop).mono (by rw [show 12*r+19+2 = 12*r+21 by omega]; omega),AtOps.seq init.within (WritesIn.read rfl) wr,
    fun e => out e e.isLt⟩

private def setup : Block :=
  .seq COO.locate <| .seq (.op (.copy 18 2)) <| .seq (.op (.load 2 23)) <|
  .seq (.op (.alu .wordAdd 13 ![23,1])) <| .seq (.op (.load 12 13)) <|
  .seq (.op (.alu .wordAdd 13 ![13,1])) <| .seq (.op (.load 19 13))
    (.op (.alu .wordAdd 13 ![13,1]))

private theorem setup_spec (zero : s.regs 0 = .inl 0) (len : s.mem 0 = .inl m)
    (src : s.regs 23 = .inl p) (table : Dense.Stored s p ⟨r,n,Y⟩)
    (hn : n < 2^w) (hr : r < 2^w) (gap : COO.height m ≤ p) (room : p+3+r*n+m < 2^w) :
    ∃ t, Exec w setup s t 17 ∧ Args n m r (p+3) (r*n) t ∧ t.mem = s.mem := by
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero len (by unfold COO.width; omega : COO.width m < 2^w)
  have ptr := (Frame.saved run.within 23 (by decide)).trans src
  refine ⟨_,run.seq <| thenDo 6 (exec_copy h.len (by omega)) <|
    thenDo 5 (exec_read (a := p) (v := .inl r) (by exact ptr)
      ((congrFun mem _).trans table.rows) (by omega) (decide_eq_true hr)) <|
    thenDo 4 (exec_wordAdd (u := p) (v := 1) (by exact ptr) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_read (a := p+1) (v := .inl n) rfl
      ((congrFun mem _).trans table.cols) (by omega) (decide_eq_true hn)) <|
    thenDo 2 (exec_wordAdd (u := p+1) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 1 (exec_read (a := p+2) (v := .inl (r*n)) rfl
      ((congrFun mem _).trans table.len) (by omega) (decide_eq_true (by omega)))
      (exec_wordAdd (u := p+2) (v := 1) rfl (by exact h.one) (by omega)),
    ⟨⟨⟨h.one,rfl⟩,rfl,rfl⟩,h.row,h.col,h.val,rfl,rfl⟩,mem⟩

def scores : Block :=
  .seq setup <| .seq (storeAt 18 20 13 19) <| .seq (.op (.alu .wordAdd 19 ![20,1])) sweep

/-- Register 23 points at the dense table and 20 receives the score vector.
The gap after the graph, for example a live factor, is left untouched. -/
theorem scores_spec (zero : s.regs 0 = .inl 0) (src : s.regs 23 = .inl p)
    (graph : OutputsSlice s.mem 0 G.cells) (table : Dense.Stored s p ⟨r,n,Y⟩)
    (hn : n < 2^w) (hr : r < 2^w) (gap : COO.height m ≤ p) (room : p+3+r*n+1+m < 2^w) :
    ∃ t, ExecWithin w scores s t (m*(12*r+21)+23) ∧
      Writes w scores s (p+3+r*n) (m+1) ∧
      slice 20 vectorEnc w
        (List.ofFn (fun e => G.weight e * estimate Y (G.src e) (G.dst e))) t ∧
      t.regs 20 = .inl (p+3+r*n) := by
  obtain ⟨len,edges⟩ := COO.unpack_arrays (A := G.coords) graph
  simp only [zero_add] at edges
  obtain ⟨d,layout,h,mem⟩ := setup_spec zero len src table hn hr gap (by omega)
  let q := p+3+r*n
  have store := exec_storeWordAt (tmp := 20) h.base h.dest (by omega : q < 2^w)
    (by decide : (18 : Reg) ≠ 20) h.edges (by omega)
  let f := (d.set 20 (.inl q)).write q (.inl m)
  have inc := exec_wordAdd (x := f) (dst := 19) (a := 20) (b := 1) (u := q) (v := 1)
    rfl h.one (by omega : q+1 < 2^w)
  let u := f.set 19 (.inl (q+1))
  have early (i : ℕ) (hi : i < q) : u.mem i = s.mem i :=
    (Function.update_of_ne hi.ne _ _).trans (congrFun mem _)
  have mat : COO.Arrays u 1 (COO.columns m) (COO.weights m) G.coords := by
    unfold q COO.height COO.weights COO.columns at *
    exact ⟨fun i => (early _ (by omega)).trans (edges.row i),
      fun i => (early _ (by omega)).trans (edges.col i),
      fun i => (early _ (by omega)).trans (edges.weight i)⟩
  have arr : ArrayAt u w (p+3) (Dense.flat Y) :=
    ⟨by omega,fun j => (early _ (by unfold q; omega)).trans (table.data j)⟩
  obtain ⟨t,run,writes,out⟩ := sweep_spec (s := u) (q := q+1)
    ⟨⟨⟨h.one,h.len⟩,h.vertices,h.base⟩,h.src,h.dst,h.weight,h.edges,rfl⟩ mat arr hn hr
    (by omega) (by unfold q; omega) room
  have ptr : t.regs 20 = .inl q := (Frame.saved run 20 (by decide)).trans rfl
  have head : t.mem q = .inl m :=
    ((WritesIn.frame writes run).2 q (by simp)).trans (Function.update_self ..)
  refine ⟨_,(layout.within.seq (store.within.seq (inc.within.seq run))).mono (by omega),
    ?_,vector_result ptr (by unfold q; omega) head out,ptr⟩
  refine AtOps.seq layout.within (WritesIn.read (by decide)) <| AtOps.seq store.within
    (writesAt h.base h.dest (by omega) (by simp)) <|
    AtOps.seq inc.within (WritesIn.read rfl) (WritesIn.mono writes ?_)
  intro j hj
  simp only [Set.mem_Ico,q] at hj ⊢
  omega

def scoresProgram : Block := .seq COO.locate <| .seq (.op (.copy 23 14)) scores

def scoreInput (G : Graph n m) (Y : Dense.Mat r n) :=
  G.cells ++ Dense.tableEnc.encode ⟨r,n,Y⟩

/-- A standalone readout on a supplied potential table. The time charge
includes locating both inputs and the output halt. Only the m entries and
their length word are stored. -/
theorem scores_run (G : Graph n m) (Y : Dense.Mat r n)
    (hw : Cslib.WordRAM.logWidth 8 (n+m+r+r*n) ≤ w) :
    let input := scoreInput G Y
    InputFits w input ∧
    Writes w scoresProgram (initial input) (COO.height m+3+r*n) (m+1) ∧
    ∃ k, ExecutesSlice w (scoresProgram.program 20) ⟨0,initial input⟩
      (vectorEnc.encode (List.ofFn (fun e => G.weight e * estimate Y (G.src e) (G.dst e)))) k ∧
      k ≤ m*(12*r+21)+35 := by
  obtain ⟨wide,cap⟩ := space_of_width hw
  have room : COO.height m+3+r*n+1+m < 2^w := by
    unfold COO.height COO.weights COO.columns
    omega
  have valid : InputFits w (scoreInput G Y) := by
    refine ⟨?_,?_⟩
    · rw [scoreInput,List.length_append,Graph.cells_length,Dense.table_length]
      dsimp
      omega
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact Workspace.triples_valid G.coords (by omega : n < 2^w) (by omega) (by omega) x h
    exact (Dense.table_fits Y (by omega : r < 2^w) (by omega) (by omega)).2 x h
  let s := initial (scoreInput G Y)
  obtain ⟨graph,table⟩ := MatrixAlgorithms.split (s := s) (l := G.cells)
    (r := Dense.tableEnc.encode ⟨r,n,Y⟩) (initial_slice _)
  rw [Graph.cells,COO.triples_length,zero_add] at table
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec (s := s) rfl (COO.unpack_arrays (A := G.coords) graph).1
    (by unfold COO.width; omega : COO.width m < 2^w)
  have cp := exec_copy (dst := 23) h.h (by omega : COO.height m < 2^w)
  let u := d.set 23 (.inl (COO.height m))
  have stored : Dense.Stored u (COO.height m) ⟨r,n,Y⟩ := by
    rw [← Dense.table_slice]
    exact show OutputsSlice d.mem _ _ from mem.symm ▸ table
  obtain ⟨_,⟨k,hk,run⟩,writing,result,_⟩ := scores_spec (G := G) (s := u) h.zero rfl
    (show OutputsSlice d.mem _ _ from mem.symm ▸ graph) stored (by omega) (by omega) le_rfl room
  have pc : scoresProgram.size < 2^8 := by decide
  exact ⟨valid,AtOps.seq loc.within (WritesIn.read (by decide))
    (AtOps.seq cp.within (WritesIn.read rfl) writing),_,
    result.halt (loc.seq (cp.seq run)) (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)),
    by omega⟩

end GraphAlgorithms.Graph.Resistance
