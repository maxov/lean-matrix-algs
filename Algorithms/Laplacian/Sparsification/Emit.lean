import Algorithms.Graph.Incidence.Assemble
import Algorithms.Laplacian.Sparsification.Theory.Sampling

/-! Write a length-prefixed array for each column of the sampled graph.
Recover original conductances from the normalized graph and the saved scale.
The implementation only reads selected scores and divides by positive values. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {n m k p a q w b : ℕ} {s d : D}

open Edges.Assemble

variable {G : Graph n m} {v : Vec m} {x : Fin k → Fin m} {r : ℕ}

structure Readable (G : Graph n m) (v : Vec m) (x : Fin k → Fin m)
    (a q r p w : ℕ) (s : D) : Prop where
  rows : s.regs 7 = .inl 1
  cols : s.regs 5 = .inl (COO.columns m)
  weights : s.regs 6 = .inl (COO.weights m)
  scale : s.regs 13 = .inr G.unitWeight
  vertices : s.regs 15 = .inl n
  size : s.regs 17 = .inr k
  keys : s.regs 18 = .inl q
  total : s.regs 19 = .inr (∑ e, v e)
  scores : s.regs 20 = .inl a
  out : s.regs 21 = .inl r
  graph : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.inUnits.coords
  picks : Indices s q x
  values : Holds s a v
  positive : ∀ i, 0 < v (x i)
  pos : 0 < ∑ i, v i
  fit : n < 2^w
  limit : p < 2^w
  arrays : COO.height m ≤ p
  ids : q+k ≤ p
  table : a+m ≤ p

private def endpoint (src : Reg) : Block :=
  .seq (loadAt 9 10 18 3) (loadAt 8 10 src 9)

private theorem endpoint_cell (h : Readable G v x a q r p w s) {src : Reg} {c : ℕ}
    (safe : Protected src) (ne : src ≠ 4) (addr : s.regs src = .inl c) {u : Fin m → Fin n}
    (stop : c+m ≤ p) (arr : Indices s c u) :
    Cell s w p (endpoint src) (fun i => .inl (u (x i)).val) 4 := by
  have lim := h.limit
  have cap := h.ids
  refine ⟨fun i => decide_eq_true ((u (x i)).isLt.trans h.fit),rfl,?_⟩
  intro i d pre idx
  have key := exec_loadWordAt (dst := 9) (tmp := 10) ((pre.reg _ (by decide) (by decide)).trans h.keys)
    idx (by omega : q+i.val < 2^w) ((x i).isLt.trans (by omega : m < 2^w))
    ((pre.mem _ (by omega)).trans (h.picks i))
  let f := (d.set 10 (.inl (q+i.val))).set 9 (.inl (x i).val)
  have keep : f.regs src = d.regs src := by
    obtain ⟨_,_,hj,hk,_⟩ := protected_ne safe
    simp [f,Data.set,hj,hk]
  have read := exec_loadWordAt (s := f) (dst := 8) (tmp := 10) (index := 9)
    (keep.trans ((pre.reg _ safe ne).trans addr)) (i := (x i).val) rfl
    (by omega : c+(x i).val < 2^w) ((u (x i)).isLt.trans h.fit)
    ((pre.mem _ (by omega)).trans (arr _))
  refine ⟨_,key.seq read,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,j8,j9,j10,_⟩ := protected_ne hj
  simp [f,Data.set,j8,j9,j10]

private def reweight : Block :=
  .seq (loadAt 9 10 18 3) <| .seq (loadAt 8 10 6 9) <| .seq (loadAt 11 10 20 9) <|
  .seq (.op (.alu .mul 8 ![8,13])) <| .seq (.op (.alu .div 11 ![11,19])) <|
  .seq (.op (.alu .mul 11 ![17,11])) (.op (.alu .div 8 ![8,11]))

private theorem reweight_cell (h : Readable G v x a q r p w s) :
    Cell s w p reweight (fun i => .inr (G.weight (x i) / (k * (v (x i) / ∑ e, v e)))) 10 := by
  have lim := h.limit
  have cap := h.ids
  have last := h.table
  have edges := h.arrays
  unfold COO.height at edges
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro i d pre idx
  have key := exec_loadWordAt (dst := 9) (tmp := 10) ((pre.reg _ (by decide) (by decide)).trans h.keys)
    idx (by omega : q+i.val < 2^w) ((x i).isLt.trans (by omega : m < 2^w))
    ((pre.mem _ (by omega)).trans (h.picks i))
  let f := (d.set 10 (.inl (q+i.val))).set 9 (.inl (x i).val)
  let z := G.inUnits.weight (x i)
  have read := exec_loadFieldAt (s := f) (dst := 8) (tmp := 10) (index := 9)
    (base := 6) (a := COO.weights m) (by exact (pre.reg _ (by decide) (by decide)).trans h.weights)
    (i := (x i).val) rfl (by omega : COO.weights m+(x i).val < 2^w) (x := z)
    ((pre.mem _ (by omega)).trans (h.graph.weight _))
  let g := (f.set 10 (.inl (COO.weights m+(x i).val))).set 8 (.inr z)
  have val := exec_loadFieldAt (s := g) (dst := 11) (tmp := 10) (index := 9)
    (base := 20) (a := a) (by exact (pre.reg _ (by decide) (by decide)).trans h.scores)
    (i := (x i).val) rfl (by omega : a+(x i).val < 2^w)
    ((pre.mem _ (by omega)).trans (h.values (x i)))
  have valid := mul_pos (show (0:ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt i.isLt)
    (div_pos (h.positive i) h.pos)
  have restore : z * G.unitWeight = G.weight (x i) := div_mul_cancel₀ _ G.unitWeight_pos.ne'
  refine ⟨_,key.seq <| read.seq <| val.seq <|
    thenDo 3 (exec_mul (x := z) (y := G.unitWeight) rfl
      (by exact (pre.reg _ (by decide) (by decide)).trans h.scale)) <|
    thenDo 2 (exec_div (x := v (x i)) (y := ∑ e, v e) rfl
      (by exact (pre.reg _ (by decide) (by decide)).trans h.total) h.pos.ne') <|
    thenDo 1 (exec_mul (x := (k:ℝ)) (y := v (x i) / ∑ e, v e)
      (by exact (pre.reg _ (by decide) (by decide)).trans h.size) rfl)
    (exec_div (x := z * G.unitWeight) rfl rfl valid.ne'),?_,idx,?_,rfl⟩
  · simp only [Data.set,Function.update_self,restore]
  intro j hj
  obtain ⟨_,j8,j9,j10,j11⟩ := protected_ne hj
  simp [g,f,Data.set,j8,j9,j10,j11]

def emit : Block := columns (endpoint 7) (endpoint 5) reweight

/-- Return a coordinate graph, including three lengths and the vertex count.
Every repetition contributes a separate reweighted record. -/
theorem emit_spec (h : Readable G v x a q p p w s) (head : Bounds s k)
    (ptr : s.regs 4 = .inl p) (room : p+COO.width k < 2^w)
    (nn : ∀ e, 0 ≤ v e / ∑ j, v j) :
    let H := sample G _ nn x
    ∃ t, Exec w emit s t (33*k+20) ∧ slice 21 Edges.graphEnc w ⟨n,k,H⟩ t ∧ t.regs 21 = .inl p ∧
      Outside s t p (COO.width k) := by
  have pre := h.arrays
  unfold COO.height COO.weights COO.columns at pre
  have row := endpoint_cell h (by decide) (by decide) h.rows (u := G.src) (by omega) h.graph.row
  have col := endpoint_cell h (by decide) (by decide) h.cols (u := G.dst)
    (by unfold COO.columns; omega) h.graph.col
  have write := columns_spec (sample G _ nn x) head ptr h.vertices h.out h.fit room row col
    (reweight_cell h)
  rw [show k*(4+4+10+15)+20 = 33*k+20 by omega] at write
  exact write

end GraphAlgorithms.Graph.Sparsification.Machine
