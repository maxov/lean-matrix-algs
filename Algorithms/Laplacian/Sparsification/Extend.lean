import Algorithms.Graph.Incidence.Assemble
import Algorithms.Laplacian.Sparsification.Theory.Augmentation
import Algorithms.Laplacian.Resistance.Request
import Algorithms.Matrix.Vector.Nonzero
import Algorithms.Matrix.Core.Copy

/-! Append the anchor star in fresh memory. Shift each old vertex up by
one and take the conductance scale from a scan of the original weights.
A forward copy moves the result to the input address of the connected
algorithm. The copy is safe even when the two ranges overlap. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Augmentation
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic Edges.Assemble
variable {n m w Y p : ℕ} {s : D} {G : Graph n m}

private structure Inputs (G : Graph n m) (w Y p : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  rows : s.regs 7 = .inl 1
  cols : s.regs 5 = .inl (COO.columns m)
  weights : s.regs 6 = .inl (COO.weights m)
  count : s.regs 16 = .inl m
  small : s.regs 17 = .inr (amount G Y)
  graph : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords
  fit : n+1 < 2^w
  len : m+n < 2^w
  room : COO.height m ≤ p
  limit : p < 2^w

private def endpoint (base : Reg) (right : Bool) : Block :=
  .branch (belowLength 3 16)
    (.seq (loadAt 8 10 base 3) (.op (.alu .wordAdd 8 ![8,1])))
    (.seq (.op (.alu .wordSub 8 ![3,16]))
      (if right then .op (.alu .wordAdd 8 ![8,1]) else .op (.const 8 (.word 0))))

private theorem endpoint_cell (h : Inputs G w Y p s) {base : Reg} {c : ℕ}
    (safe : Protected base) (ne : base ≠ 4) (addr : s.regs base = .inl c)
    {u : Fin m → Fin n} (stop : c+m ≤ p) (arr : Indices s c u) (right : Bool) :
    Cell s w p (endpoint base right)
      (fun i => .inl (Fin.append (fun e => (u e).succ)
        (if right then Fin.succ else fun _ : Fin n => 0) i).val) 4 := by
  have cap := h.len
  have fit := h.fit
  have lim := h.limit
  refine ⟨fun i => decide_eq_true (Nat.lt_trans (Fin.isLt _) fit),by cases right <;> rfl,?_⟩
  intro i d pre idx
  have count := (pre.reg _ (by decide) (by decide)).trans h.count
  have one := (pre.reg _ (by decide) (by decide)).trans h.one
  have test := wordLt_eval (i.isLt.trans cap) (by omega : m < 2^w) idx count
  induction i using Fin.addCases with
  | left e =>
    rw [Fin.append_left]
    have step := exec_loadWordAt (w := w) (dst := 8) (tmp := 10) ((pre.reg _ safe ne).trans addr)
      idx (by simp only [Fin.val_castAdd]; omega)
      ((u e).isLt.trans (by omega : n < 2^w)) ((pre.mem _ (by simp only [Fin.val_castAdd]; omega)).trans (arr e))
    refine ⟨_,.branch_pos (n := 3) (test.trans (by simp)) (step.seq
      (exec_wordAdd (u := (u e).val) rfl (v := 1) (by exact one) (by omega))),rfl,idx,?_,rfl⟩
    intro j hj
    obtain ⟨_,j8,_,j10,_⟩ := protected_ne hj
    simp [Data.set,j8,j10]
  | right e =>
    rw [Fin.append_right]
    have sub := exec_wordSub (dst := 8) idx count ((Fin.natAdd m e).isLt.trans cap) (by simp)
    have no := test.trans (show some (decide ((Fin.natAdd m e).val < m)) = some false by simp)
    have keep (x : ℕ ⊕ ℝ) : Keep d ((d.set 8 (.inl ((Fin.natAdd m e).val-m))).set 8 x) := by
      intro j hj
      simp [Data.set,(protected_ne hj).2.1]
    cases right
    · exact ⟨_,.branch_neg (n := 2) no (sub.seq (exec_word (Nat.two_pow_pos w))),rfl,idx,keep _,rfl⟩
    refine ⟨_,.branch_neg (n := 2) no (sub.seq (exec_wordAdd
      (u := (Fin.natAdd m e).val-m) rfl (v := 1) (by exact one) (by simp only [Fin.val_natAdd]; omega))),?_,idx,keep _,rfl⟩
    simp [Data.set]

private def conductance : Block :=
  .branch (belowLength 3 16) (loadAt 8 10 6 3) (.op (.copy 8 17))

private theorem weight_cell (h : Inputs G w Y p s) :
    Cell s w p conductance (fun i => .inr ((augment G Y).weight i)) 3 := by
  have cap := h.len
  have lim := h.limit
  have stop := h.room
  unfold COO.height at stop
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro i d pre idx
  have test := wordLt_eval (i.isLt.trans cap) (by omega : m < 2^w) idx
    ((pre.reg _ (by decide) (by decide)).trans h.count)
  induction i using Fin.addCases with
  | left e =>
    have read := exec_loadFieldAt (w := w) (dst := 8) (tmp := 10)
      ((pre.reg _ (by decide) (by decide)).trans h.weights) idx
      (by simp only [Fin.val_castAdd]; omega)
      ((pre.mem _ (by simp only [Fin.val_castAdd]; omega)).trans (h.graph.weight e))
    refine ⟨_,.branch_pos (n := 2) (test.trans (by simp)) read,?_,idx,?_,rfl⟩
    · simp [augment,Data.set,Graph.coords]
    intro j hj
    obtain ⟨_,j8,_,j10,_⟩ := protected_ne hj
    simp [Data.set,j8,j10]
  | right e =>
    refine ⟨_,.branch_neg (n := 1) (test.trans (by simp))
      (exec_realCopy ((pre.reg _ (by decide) (by decide)).trans h.small)),?_,idx,?_,rfl⟩
    · simp [augment,Data.set]
    intro j hj
    simp [Data.set,(protected_ne hj).2.1]

private def scan (m : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word m))) <|
  .seq (.op (.const 4 (.word (COO.weights m)))) findUnit

private theorem scan_spec (data : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (room : COO.width m < 2^w) :
    ∃ d, Exec w (scan m) s d (m*13+11) ∧ d.regs 8 = .inr G.unitWeight ∧
      d.regs 1 = .inl 1 ∧ d.mem = s.mem := by
  unfold COO.width COO.height at room
  let z := ((s.set 1 (.inl 1)).set 2 (.inl m)).set 4 (.inl (COO.weights m))
  obtain ⟨d,run,val,head,_,mem⟩ := findUnit_spec (s := z) (x := G.weight)
    ⟨rfl,rfl⟩ rfl (by omega : m < 2^w) (by omega : COO.weights m+m ≤ 2^w)
    (fun i => data.weight i)
  refine ⟨d,?_,val,head.one,mem⟩
  rw [show m*13+11 = 1+(1+(1+(m*13+8))) by omega]
  exact (exec_word (by omega : 1 < 2^w)).seq <| (exec_word (by omega : m < 2^w)).seq <|
    (exec_word (by omega : COO.weights m < 2^w)).seq run

def factor (n m Y : ℕ) := 8*Y*(n+1)*(m+1)
def start (m : ℕ) := COO.width m+2

private def setup (n m Y : ℕ) : Block :=
  .seq (.op (.const 17 (.word (factor n m Y)))) <|
  .seq (.op (.alu .toField 17 ![17])) <| .seq (.op (.alu .div 17 ![8,17])) <|
  .seq (.op (.const 2 (.word (m+n)))) <| .seq (.op (.const 4 (.word (start m)))) <|
  .seq (.op (.const 5 (.word (COO.columns m)))) <|
  .seq (.op (.const 6 (.word (COO.weights m)))) <| .seq (.op (.const 7 (.word 1))) <|
  .seq (.op (.const 15 (.word (n+1)))) <| .seq (.op (.const 16 (.word m)))
    (.op (.const 21 (.word (start m))))

private theorem setup_spec (hy : 0 < Y) (unit : s.regs 8 = .inr G.unitWeight)
    (one : s.regs 1 = .inl 1) (data : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.coords)
    (wide : factor n m Y < 2^w) (room : start m + COO.width (m+n) < 2^w) :
    ∃ d, Exec w (setup n m Y) s d 11 ∧ Inputs G w Y (start m) d ∧
      Bounds d (m+n) ∧ d.regs 4 = .inl (start m) ∧ d.regs 15 = .inl (n+1) ∧
      d.regs 21 = .inl (start m) := by
  have pos : (factor n m Y : ℝ) ≠ 0 := by unfold factor; positivity
  have eq : G.unitWeight / (factor n m Y : ℝ) = amount G Y := by simp [factor,amount]
  have limit : start m < 2^w := by omega
  have full := room
  unfold start COO.width COO.height COO.weights COO.columns at full
  have c : COO.columns m < 2^w := by unfold COO.columns; omega
  have v : COO.weights m < 2^w := by unfold COO.weights COO.columns; omega
  refine ⟨_,thenDo 10 (exec_word wide) <| thenDo 9 (exec_toField rfl wide) <|
    thenDo 8 (exec_div (x := G.unitWeight) (by exact unit) rfl pos) <|
    thenDo 7 (exec_word (by omega : m+n < 2^w)) <| thenDo 6 (exec_word limit) <|
    thenDo 5 (exec_word c) <| thenDo 4 (exec_word v) <|
    thenDo 3 (exec_word (by omega : 1 < 2^w)) <| thenDo 2 (exec_word (by omega : n+1 < 2^w)) <|
    (exec_word (by omega : m < 2^w)).seq (exec_word limit),?_,⟨one,rfl⟩,rfl,rfl,rfl⟩
  exact ⟨one,rfl,rfl,rfl,rfl,congrArg Sum.inr eq,⟨data.row,data.col,data.weight⟩,by omega,by omega,
    by unfold start COO.width; omega,limit⟩

private def shift (k : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word (COO.width k)))) <|
  .seq (.op (.const 4 (.word 0))) (Kernel.copy 21)

private theorem shift_spec {k : ℕ} {H : Graph n k} (src : slice 21 Edges.graphEnc w ⟨n,k,H⟩ s)
    (addr : s.regs 21 = .inl p) (room : p+COO.width k < 2^w) :
    ∃ t, Exec w (shift k) s t (COO.width k * 7 + 6) ∧
      OutputsSlice t.mem 0 (Edges.graphEnc.encode ⟨n,k,H⟩) := by
  obtain ⟨q,pos,_,_,cells,valid⟩ := src
  obtain rfl : p = q := Sum.inl.inj (addr.symm.trans pos)
  let z := ((s.set 1 (.inl 1)).set 2 (.inl (COO.width k))).set 4 (.inl 0)
  have fit : COO.width k < 2^w := by omega
  obtain ⟨t,run,out,_,_⟩ := copySlice (s := z) (p := 0) (src := 21) (q := p)
    ⟨rfl,rfl⟩ rfl addr (by decide) fit (by omega) room.le (.inr (Nat.zero_le _))
    (Resistance.graph_length H) cells valid
  refine ⟨t,?_,out⟩
  rw [show COO.width k * 7 + 6 = 1+(1+(1+(1+(COO.width k * 7 + 2)))) by omega]
  exact (exec_word (by unfold COO.width at fit; omega : 1 < 2^w)).seq <|
    (exec_word fit).seq <| (exec_word (Nat.two_pow_pos w)).seq run

def extend (n m Y : ℕ) : Block :=
  .seq (scan m) <| .seq (setup n m Y) <|
    .seq (columns (endpoint 7 false) (endpoint 5 true) conductance) (shift (m+n))

def extendTime (n m : ℕ) := 13*m + 47*(m+n) + 76

theorem extend_spec (src : OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (hy : 0 < Y) (wide : factor n m Y < 2^w) (room : start m + COO.width (m+n) < 2^w) :
    ∃ t, Exec w (extend n m Y) s t (extendTime n m) ∧
      OutputsSlice t.mem 0 (Edges.graphEnc.encode ⟨n+1,m+n,augment G Y⟩) := by
  obtain ⟨arr,_⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) src
  obtain ⟨_,mat⟩ := COO.unpack_arrays (s := s) (A := G.coords) arr
  simp only [zero_add] at mat
  obtain ⟨a,scanRun,val,one,mem⟩ := scan_spec (G := G) mat
    (by unfold start at room; omega : COO.width m < 2^w)
  have moved : COO.Arrays a 1 (COO.columns m) (COO.weights m) G.coords :=
    ⟨fun i => (congrFun mem _).trans (mat.row i),fun i => (congrFun mem _).trans (mat.col i),
      fun i => (congrFun mem _).trans (mat.weight i)⟩
  obtain ⟨d,args,h,head,ptr,vertices,out⟩ := setup_spec hy val one moved wide room
  have row := endpoint_cell h (by decide) (by decide) h.rows (u := G.src)
    (by unfold start COO.width COO.height COO.weights COO.columns; omega) h.graph.row false
  have col := endpoint_cell h (by decide) (by decide) h.cols (u := G.dst)
    (by unfold start COO.width COO.height COO.weights COO.columns; omega) h.graph.col true
  obtain ⟨e,run,slice,addr,_⟩ := columns_spec (augment G Y) head ptr vertices out h.fit room
    row col (weight_cell h)
  obtain ⟨t,copy,out⟩ := shift_spec slice addr room
  refine ⟨t,?_,out⟩
  rw [show extendTime n m = m*13+11+(11+((m+n)*(4+4+3+15)+20+(COO.width (m+n)*7+6))) by
    unfold extendTime COO.width COO.height COO.weights COO.columns; omega]
  exact scanRun.seq (args.seq (run.seq copy))

open RAMLib.Parameters Resistance.Request

theorem extend_template :
    Template Dimensions.bank (fun d => extend d.n d.m d.Y) := by
  obtain ⟨hn,hm,_,hy⟩ := Dimensions.args
  unfold extend scan setup shift factor start COO.width COO.height COO.weights COO.columns
  parameter_code <;> parameter_arith

end GraphAlgorithms.Graph.Sparsification.Augmentation
