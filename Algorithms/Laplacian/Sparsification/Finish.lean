import Algorithms.Laplacian.Sparsification.Emit
import Algorithms.Laplacian.Sampling.Quantile.Weighted
import Algorithms.Laplacian.Resistance.Prepare
import Computation.Algebraic.Winner

/-! Given a normalized graph, scores and a packed tape, produce the original
scale spectral sample. The memory before the workspace is read only. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic GraphAlgorithms.Quantile
variable {n m k R a q p w : ℕ} {s : D} {v : Vec m} {G : Graph n m} {x : Fin k → Fin m}

private def start : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 20)) <|
  .seq (.op (.alu .wordAdd 15 ![20,1])) <| .seq (.op (.copy 5 23)) <|
  .seq (.op (.alu .wordAdd 4 ![5,21])) <| .seq (.op (.copy 6 4)) <|
  .seq (.op (.copy 16 21)) (.op (.alu .toField 17 ![22]))

private theorem start_spec (src : s.regs 20 = .inl a) (size : s.mem a = .inl m)
    (count : s.regs 21 = .inl k) (radix : s.regs 22 = .inl R) (tape : s.regs 23 = .inl q)
    (sep : a+1+m ≤ q) (fit : q+k < 2^w) (wide : R < 2^w) :
    ∃ t, Exec w start s t 8 ∧ Quantile.Machine.DrawArgs t m k R (a+1) q (q+k) ∧
      t.regs 20 = .inl a ∧ t.mem = s.mem := by
  exact ⟨_,thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_read (a := a) (v := .inl m) (by exact src) size (by omega)
      (decide_eq_true (by omega))) <|
    thenDo 5 (exec_wordAdd (u := a) (v := 1) (by exact src) rfl (by omega)) <|
    thenDo 4 (exec_copy (n := q) (by exact tape) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := q) (v := k) rfl (by exact count) fit) <|
    thenDo 2 (exec_copy (n := q+k) rfl fit) <|
    thenDo 1 (exec_copy (n := k) (by exact count) (by omega))
      (exec_toField (i := R) (by exact radix) wide),
    ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,src,rfl⟩

private def locate : Block :=
  .seq (.op (.copy 19 7)) <| .seq (.op (.const 0 (.word 0))) COO.locate

private def setup : Block :=
  .seq (.op (.load 13 12)) <| .seq (.op (.load 15 14)) <|
  .seq (.op (.alu .toField 17 ![16])) <| .seq (.op (.alu .wordAdd 18 ![18,1])) <|
  .seq (.op (.alu .wordAdd 20 ![20,1])) <| .seq (.op (.copy 2 16)) <|
  .seq (.op (.alu .wordAdd 4 ![18,2])) (.op (.copy 21 4))

private theorem setup_spec (head : COO.Located s m) (scale : s.mem (COO.width m) = .inr G.unitWeight)
    (vertices : s.mem (COO.height m) = .inl n)
    (graph : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.inUnits.coords)
    (picks : Indices s (q+1) x) (data : Holds s (a+1) v)
    (src : s.regs 20 = .inl a) (count : s.regs 16 = .inl k)
    (ids : s.regs 18 = .inl q) (sum : s.regs 19 = .inr (∑ e, v e))
    (pos : 0 < ∑ e, v e) (ok : ∀ i, 0 < v (x i))
    (sep : COO.width m < a) (gap : a+1+m ≤ q) (hn : n < 2^w) (fit : q+1+k < 2^w) :
    ∃ t, Exec w setup s t 8 ∧ Readable G v x (a+1) (q+1) (q+1+k) (q+1+k) w t ∧
      Bounds t k ∧ t.regs 4 = .inl (q+1+k) ∧ t.mem = s.mem := by
  unfold COO.width at sep
  exact ⟨_,thenDo 7 (exec_read head.w scale (by unfold COO.width; omega) rfl) <|
    thenDo 6 (exec_read (a := COO.height m) (v := .inl n) (by exact head.h)
      vertices (by omega) (decide_eq_true hn)) <|
    thenDo 5 (exec_toField (i := k) (by exact count) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := q) (v := 1) (by exact ids) (by exact head.one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := a) (v := 1) (by exact src) (by exact head.one) (by omega)) <|
    thenDo 2 (exec_copy (n := k) (by exact count) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := q+1) (v := k) rfl rfl fit) (exec_copy (n := q+1+k) rfl fit),
    ⟨head.row,head.col,head.val,rfl,rfl,rfl,rfl,sum,rfl,rfl,
      ⟨graph.row,graph.col,graph.weight⟩,picks,data,ok,pos,hn,fit,by omega,le_rfl,by omega⟩,
    ⟨head.one,rfl⟩,rfl,rfl⟩

private theorem locate_spec (total : s.regs 7 = .inr (∑ i, v i)) (len : s.mem 0 = .inl m)
    (room : COO.width m < 2^w) :
    ∃ t, Exec w locate s t 12 ∧ COO.Located t m ∧ t.regs 19 = .inr (∑ i, v i) ∧
      (∀ i : Reg, 15 ≤ i.val → i ≠ 19 → t.regs i = s.regs i) ∧ t.mem = s.mem := by
  let d := (s.set 19 (.inr (∑ i, v i))).set 0 (.inl 0)
  obtain ⟨t,run,h,mem⟩ := COO.locate_spec (s := d) rfl len room
  have fr := Frame.scratch run.within {i | i.val < 15} (by decide)
  refine ⟨t,(exec_realCopy total).seq ((exec_word (Nat.two_pow_pos w)).seq run),h,
    fr.reg 19 (by decide),?_,mem⟩
  intro i hi ne
  rw [fr.reg i (by exact not_lt.mpr hi)]
  have nz : i ≠ 0 := by rintro rfl; revert hi; decide
  simp [d,Data.set,nz,ne]

def finish : Block :=
  .seq start <| .seq Quantile.Machine.weighted <| .seq locate (.seq setup emit)

def output (m k q : ℕ) := q+k+m+1+k

def finishTime (m k : ℕ) := 9*m + k*(10*Nat.clog 2 m + 50) + 61

theorem finish_spec (src : s.regs 20 = .inl a) (count : s.regs 21 = .inl k)
    (radix : s.regs 22 = .inl R) (tape : s.regs 23 = .inl q)
    (graph : OutputsSlice s.mem 0 (Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight)))
    (scores : OutputsSlice s.mem a (vectorEnc.encode (List.ofFn v)))
    (z : Fin k → Fin R) (words : ∀ i, s.mem (q+i.val) = .inl (z i).val)
    (hm : 0 < m) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (sep : COO.width m < a) (gap : a+1+m ≤ q)
    (hn : n < 2^w) (wide : R < 2^w) (room : output m k q+COO.width k < 2^w) :
    let H := sample G (fun e => v e / ∑ j, v j) (fun e => div_nonneg (nn e) pos.le)
      (ticket hm v ∘ z)
    ∃ t, ExecWithin w finish s t (finishTime m k) ∧
      slice 21 Edges.graphEnc w ⟨n,k,H⟩ t ∧ t.regs 21 = .inl (output m k q) ∧
      Outside s t (q+k) (m+1+k+COO.width k) := by
  unfold output at room
  obtain ⟨size,vals⟩ := vector_slice.mp scores
  obtain ⟨d,init,args,source,mem⟩ := start_spec src size count radix tape gap (by omega) wide
  obtain ⟨e,run,picks,ok,total,_,num,ids,saved,fr⟩ := Quantile.Machine.weighted_spec args
    (v := v) (fun i => (congrFun mem _).trans (vals i)) hm nn pos z
    (fun i => (congrFun mem _).trans (words i)) (by omega) le_rfl (by omega) wide
  obtain ⟨edges,scale⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨n,m,G.inUnits⟩)
    (r := [Sum.inr (α := ℕ) G.unitWeight]) graph
  rw [Resistance.graph_length,zero_add,outputsSlice_cons] at scale
  obtain ⟨arr,number⟩ := MatrixAlgorithms.split (l := COO.triplesEnc.encode G.inUnits.coords.triples)
    (r := [Sum.inl (β := ℝ) n]) edges
  rw [COO.triples_length,zero_add,outputsSlice_cons] at number
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.inUnits.coords) arr
  simp only [zero_add] at mat
  have same (i : ℕ) (hi : i < q+k) : e.mem i = s.mem i :=
    (fr i (.inl hi)).trans (congrFun mem i)
  obtain ⟨f,layout,h,sum,live,rest⟩ := locate_spec (v := v) total ((same _ (by omega)).trans len)
    (by omega : COO.width m < 2^w)
  have before (i : ℕ) (hi : i < q+k) : f.mem i = s.mem i :=
    (congrFun rest i).trans (same i hi)
  have space := sep
  unfold COO.width COO.height COO.weights COO.columns at space
  have gr : COO.Arrays f 1 (COO.columns m) (COO.weights m) G.inUnits.coords :=
    ⟨fun i => (before _ (by omega)).trans (mat.row i),
     fun i => (before _ (by unfold COO.columns; omega)).trans (mat.col i),
     fun i => (before _ (by unfold COO.weights COO.columns; omega)).trans (mat.weight i)⟩
  obtain ⟨u,prepare,read,head,ptr,equal⟩ := setup_spec (x := ticket hm v ∘ z) h
    ((before _ (by omega)).trans scale.1)
    ((before _ (by unfold COO.height COO.weights COO.columns; omega)).trans number.1) gr
    (fun i => (congrFun rest _).trans ((index_slice.mp picks).2 i))
    (fun i => (before _ (by omega)).trans (vals i))
    ((live _ (by decide) (by decide)).trans ((saved _ (by decide)).trans source))
    ((live _ (by decide) (by decide)).trans num) ((live _ (by decide) (by decide)).trans ids)
    sum pos ok sep (by omega) hn (by omega)
  obtain ⟨t,write,result,addr,other⟩ := emit_spec read head ptr room (fun i => div_nonneg (nn _) pos.le)
  refine ⟨t,(init.within.seq (run.seq (layout.seq (prepare.seq write)).within)).mono ?_,
    result,addr,fun i hi => (other _ (by omega)).trans ((congrFun equal _).trans
      ((congrFun rest _).trans ((fr _ (by omega)).trans (congrFun mem _))))⟩
  unfold finishTime Quantile.Machine.drawTime
  apply le_of_eq
  ring

end GraphAlgorithms.Graph.Sparsification.Machine
