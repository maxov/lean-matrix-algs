import Algorithms.Graph.Incidence.Assemble
import Algorithms.Laplacian.Sparsification.Theory.Augmentation

/-!
# Project a sampled coordinate graph in linear time

Read k and n+1 from the graph in memory. Copy each endpoint with a
saturating decrement and zero the weight exactly when an endpoint is
the anchor. Every branch has constant instruction count.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Augmentation
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic Edges.Assemble
variable {n k p q a w : ℕ} {s : D} {H : Graph (n+1) k}

private def endpoint (src : Reg) : Block :=
  .seq (loadAt 8 10 src 3) (.branch (belowLength 0 8) (.op (.alu .wordSub 8 ![8,1])) .skip)

private theorem endpoint_cell (hn : 0 < n) (fit : n+1 < 2^w)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (room : p < 2^w)
    {src : Reg} (safe : Protected src) (ne : src ≠ 4) (addr : s.regs src = .inl a)
    (stop : a+k ≤ p) {u : Fin k → Fin (n+1)} (arr : Indices s a u) :
    Cell s w p (endpoint src) (fun i => .inl (lower hn (u i)).val) 4 := by
  refine ⟨fun i => decide_eq_true ((lower hn (u i)).isLt.trans (by omega)),rfl,?_⟩
  intro i d pre idx
  have read := exec_loadWordAt (dst := 8) (tmp := 10) ((pre.reg _ safe ne).trans addr)
    idx (by omega : a+i.val < 2^w) ((u i).isLt.trans fit)
    ((pre.mem _ (by omega)).trans (arr i))
  let f := (d.set 10 (.inl (a+i.val))).set 8 (.inl (u i).val)
  have test := wordLt_eval (s := f) (idx := 0) (len := 8)
    (by omega : 0 < 2^w) ((u i).isLt.trans fit)
    (by exact (pre.reg _ (by decide) (by decide)).trans zero) rfl
  by_cases hit : 0 < (u i).val
  · have sub := exec_wordSub (s := f) (a := 8) (b := 1) (dst := 8) (i := (u i).val)
      (j := 1) rfl (by exact (pre.reg _ (by decide) (by decide)).trans one)
      ((u i).isLt.trans fit) hit
    refine ⟨_,read.seq (.branch_pos (n := 1) (test.trans (by simp [hit])) sub),rfl,idx,?_,rfl⟩
    intro j hj
    obtain ⟨_,h8,_,h10,_⟩ := protected_ne hj
    simp [f,Data.set,h8,h10]
  refine ⟨f,read.seq (.branch_neg (n := 0) (test.trans (by simp [hit])) .skip),?_,idx,?_,rfl⟩
  · exact congrArg Sum.inl (show (u i).val = (u i).val-1 by omega)
  intro j hj
  obtain ⟨_,h8,_,h10,_⟩ := protected_ne hj
  simp [f,Data.set,h8,h10]

-- Pad the first rejection by one constant write to balance both tests.
private def weight : Block :=
  let z : Block := .op (.const 8 (.rational 0))
  .seq (loadAt 9 10 7 3) <| .seq (loadAt 11 10 5 3) <|
    .branch (belowLength 0 9) (.branch (belowLength 0 11) (loadAt 8 10 6 3) z) (.seq z z)

private theorem weight_cell (hn : 0 < n) (fit : n+1 < 2^w)
    (zero : s.regs 0 = .inl 0) (room : q+COO.width k < 2^w)
    (rows : s.regs 7 = .inl (q+1)) (cols : s.regs 5 = .inl (q+COO.columns k))
    (weights : s.regs 6 = .inl (q+COO.weights k))
    (arr : COO.Arrays s (q+1) (q+COO.columns k) (q+COO.weights k) H.coords) :
    Cell s w (q+COO.width k) weight (fun i => .inr ((project hn H).weight i)) 8 := by
  have r : q+1+k ≤ q+COO.width k := by unfold COO.width COO.height COO.weights COO.columns; omega
  have c : q+COO.columns k+k ≤ q+COO.width k := by unfold COO.width COO.height COO.weights; omega
  have v : q+COO.weights k+k ≤ q+COO.width k := by unfold COO.width COO.height; omega
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro i d pre idx
  have row := exec_loadWordAt (dst := 9) (tmp := 10) ((pre.reg _ (by decide) (by decide)).trans rows)
    idx (by omega : q+1+i.val < 2^w) ((H.src i).isLt.trans fit)
    ((pre.mem _ (by omega)).trans (arr.row i))
  let f := (d.set 10 (.inl (q+1+i.val))).set 9 (.inl (H.src i).val)
  have col := exec_loadWordAt (s := f) (dst := 11) (tmp := 10) (base := 5) (index := 3)
    (a := q+COO.columns k) (by exact (pre.reg _ (by decide) (by decide)).trans cols)
    (i := i.val) idx (by omega : q+COO.columns k+i.val < 2^w) ((H.dst i).isLt.trans fit)
    ((pre.mem _ (by omega)).trans (arr.col i))
  let g := (f.set 10 (.inl (q+COO.columns k+i.val))).set 11 (.inl (H.dst i).val)
  have z : g.regs 0 = .inl 0 := (pre.reg _ (by decide) (by decide)).trans zero
  have t₁ := wordLt_eval (len := 9) (by omega : 0 < 2^w) ((H.src i).isLt.trans fit) z rfl
  have t₂ := wordLt_eval (len := 11) (by omega : 0 < 2^w) ((H.dst i).isLt.trans fit) z rfl
  by_cases h : H.src i = 0
  · refine ⟨_,row.seq (col.seq (.branch_neg (n := 2) (t₁.trans (by simp [h]))
      (exec_zero.seq exec_zero))),?_,idx,?_,rfl⟩
    · simp [project,h,Data.set]
    intro j hj
    obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
    simp [f,Data.set,h8,h9,h10,h11]
  have yes := t₁.trans (show some (decide (0 < (H.src i).val)) = some true by
    exact congrArg some (decide_eq_true (Fin.pos_iff_ne_zero.mpr h)))
  by_cases h' : H.dst i = 0
  · refine ⟨_,row.seq (col.seq (.branch_pos (n := 3) yes
      (.branch_neg (n := 1) (t₂.trans (by simp [h'])) exec_zero))),?_,idx,?_,rfl⟩
    · simp [project,h',Data.set]
    intro j hj
    obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
    simp [f,Data.set,h8,h9,h10,h11]
  have right := t₂.trans (show some (decide (0 < (H.dst i).val)) = some true by
    exact congrArg some (decide_eq_true (Fin.pos_iff_ne_zero.mpr h')))
  have val := exec_loadFieldAt (s := g) (dst := 8) (tmp := 10) (base := 6) (index := 3)
    (a := q+COO.weights k) (by exact (pre.reg _ (by decide) (by decide)).trans weights)
    (i := i.val) idx (by omega : q+COO.weights k+i.val < 2^w)
    ((pre.mem _ (by omega)).trans (arr.weight i))
  refine ⟨_,row.seq (col.seq (.branch_pos (n := 3) yes (.branch_pos right val))),?_,idx,?_,rfl⟩
  · simp [project,h,h',Data.set,coords]
  intro j hj
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
  simp [g,f,Data.set,h8,h9,h10,h11]

private def setup : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 2 21)) <| .seq (.op (.alu .wordAdd 12 ![2,1])) <|
  .seq (.op (.alu .wordAdd 7 ![21,1])) <| .seq (.op (.alu .wordAdd 5 ![7,12])) <|
  .seq (.op (.alu .wordAdd 6 ![5,12])) <| .seq (.op (.alu .wordAdd 14 ![6,2])) <|
  .seq (.op (.load 15 14)) <| .seq (.op (.alu .wordSub 15 ![15,1])) <|
  .seq (.op (.alu .wordAdd 21 ![14,1])) (.op (.copy 4 21))

private theorem setup_spec (fit : n+1 < 2^w) (addr : s.regs 21 = .inl q)
    (room : q+COO.width k < 2^w)
    (num : s.mem q = .inl k) (vertices : s.mem (q+COO.height k) = .inl (n+1)) :
    ∃ d, Exec w setup s d 12 ∧ d.regs 0 = .inl 0 ∧
      COO.Pointers d k (q+1) (q+COO.columns k) (q+COO.weights k) (k+1) (q+COO.width k) ∧
      d.regs 15 = .inl n ∧ d.regs 21 = .inl (q+COO.width k) ∧ d.mem = s.mem := by
  have col : q+1+(k+1) = q+COO.columns k := by unfold COO.columns; omega
  have val : q+1+(k+1)+(k+1) = q+COO.weights k := by unfold COO.weights COO.columns; omega
  have last : q+1+(k+1)+(k+1)+k = q+COO.height k := by unfold COO.height; omega
  have dest : q+1+(k+1)+(k+1)+k+1 = q+COO.width k := by unfold COO.width; omega
  unfold setup
  refine ⟨_,thenDo 11 (exec_word (by omega : 0 < 2^w)) <|
    thenDo 10 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 9 (exec_read (a := q) (v := .inl k) (by exact addr) num (by omega)
      (decide_eq_true (by omega : k < 2^w))) <|
    thenDo 8 (exec_wordAdd (u := k) (v := 1) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := q) (v := 1) (by exact addr) rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := q+1) (v := k+1) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := q+1+(k+1)) (v := k+1) rfl rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := q+1+(k+1)+(k+1)) (v := k) rfl rfl (by omega)) <|
    thenDo 3 (exec_read (a := q+COO.height k) (v := .inl (n+1)) (by exact congrArg Sum.inl last)
      vertices (by omega) (decide_eq_true fit)) <|
    thenDo 2 (exec_wordSub (i := n+1) (j := 1) rfl rfl fit (by omega)) <|
    thenDo 1 (exec_wordAdd (u := q+1+(k+1)+(k+1)+k) (v := 1) rfl rfl (by omega))
      (exec_copy (n := q+1+(k+1)+(k+1)+k+1) rfl (by omega)),rfl,
      ⟨⟨rfl,rfl⟩,rfl,congrArg Sum.inl col,congrArg Sum.inl val,rfl,congrArg Sum.inl dest⟩,
      rfl,congrArg Sum.inl dest,rfl⟩

/-- A single block for all dimensions. Register 21 points to the input
on entry and to the immediately following output on return. -/
def projection : Block := .seq setup (columns (endpoint 7) (endpoint 5) weight)

theorem projection_spec (hn : 0 < n) (fit : n+1 < 2^w)
    (input : slice 21 Edges.graphEnc w ⟨n+1,k,H⟩ s) (addr : s.regs 21 = .inl q)
    (room : q+COO.width k+COO.width k < 2^w) :
    ∃ t, Exec w projection s t (31*k+32) ∧
      slice 21 Edges.graphEnc w ⟨n,k,project hn H⟩ t ∧
      t.regs 21 = .inl (q+COO.width k) ∧ Outside s t (q+COO.width k) (COO.width k) := by
  obtain ⟨a,ptr,_,_,cells,_⟩ := input
  have eq : a = q := Sum.inl.inj (ptr.symm.trans addr)
  subst a
  obtain ⟨raw,size⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode H.coords.triples)
    (r := [.inl (n+1)]) cells
  rw [COO.triples_length,outputsSlice_cons] at size
  obtain ⟨num,arr⟩ := COO.unpack_arrays (A := H.coords) raw
  have enough : q+COO.width k < 2^w := by omega
  obtain ⟨d,start,zero,base,vertices,out,mem⟩ := setup_spec fit addr enough num size.1
  have r : q+1+k ≤ q+COO.width k := by unfold COO.width COO.height COO.weights COO.columns; omega
  have c : q+COO.columns k+k ≤ q+COO.width k := by unfold COO.width COO.height COO.weights; omega
  have v : q+COO.weights k+k ≤ q+COO.width k := by unfold COO.width COO.height; omega
  have data := arr.keep (d := d) (len := 0) (fun i _ => congrFun mem i) r c v
  have left := endpoint_cell hn fit zero base.one enough (by decide) (by decide)
    base.rows r data.row
  have right := endpoint_cell hn fit zero base.one enough (by decide) (by decide)
    base.cols c data.col
  have value := weight_cell hn fit zero enough base.rows base.cols base.weights data
  obtain ⟨t,run,result,ret,frame⟩ := columns_spec (project hn H) base.toBounds base.dest
    vertices out (by omega) room left right value
  rw [show 31*k+32 = 12+(k*(4+4+8+15)+20) by omega]
  exact ⟨t,start.seq run,result,ret,fun i hi => (frame i hi).trans (congrFun mem i)⟩

end GraphAlgorithms.Graph.Sparsification.Augmentation
