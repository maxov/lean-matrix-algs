import Algorithms.Graph.Incidence.Unit
import Algorithms.Laplacian.Sparsification.Theory.Sampling
import Algorithms.Matrix.Sparse.Compact

/-! Write a length-prefixed array for each column of the sampled graph.
Recover original conductances from the normalized graph and the saved scale.
The implementation only reads selected scores and divides by positive values. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {n m k p a q w b : ℕ} {s d : D}

private structure Saved (s d : D) (p : ℕ) : Prop where
  reg : ∀ j, Protected j → j ≠ 4 → d.regs j = s.regs j
  mem : ∀ i < p, d.mem i = s.mem i

private structure Cell (s : D) (w p : ℕ) (body : Block) (z : Fin k → ℕ ⊕ ℝ) (b : ℕ) : Prop where
  valid : ∀ j, admissible w (z j) = true
  pure : readOnly body
  eval : ∀ (i : Fin k) d, Saved s d p → d.regs 3 = .inl i.val →
    ∃ t, Exec w body d t b ∧ t.regs 8 = z i ∧ t.regs 3 = .inl i.val ∧ Keep d t ∧ t.mem = d.mem

private def append (body : Block) : Block :=
  .seq (Dense.putWord 2) (.seq (update body) COO.next)

private theorem append_spec {z : Fin k → ℕ ⊕ ℝ} {body : Block}
    (head : Bounds d k) (ptr : d.regs 4 = .inl a) (h : Saved s d p) (sep : p ≤ a)
    (room : a+1+k < 2^w) (gen : Cell s w p body z b) :
    ∃ t, Exec w (append body) d t (k*(b+5)+6) ∧ t.regs 4 = .inl (a+(k+1)) ∧
      Bounds t k ∧ Saved s t p ∧ t.mem a = .inl k ∧
      (∀ i, t.mem (a+1+i.val) = z i) ∧ Outside d t a (k+1) := by
  have put := Dense.put_spec ptr head.one head.len (by omega : k < 2^w) (by omega)
  let e := (d.write a (.inl k)).set 4 (.inl (a+1))
  have base : Saved s e p := by
    constructor
    · intro i hi ne
      simp [e,Data.write,Data.set,ne,h.reg i hi ne]
    intro i hi
    simp [e,Data.write,Data.set,show i ≠ a by omega,h.mem i hi]
  obtain ⟨u,run,_,out,keep,fr⟩ := updateCells_spec (s := e) gen.valid
    ⟨head.one,head.len⟩ (p := a+1) rfl (by omega) room.le gen.pure fun i f st =>
      gen.eval i f ⟨fun j hj ne => (st.keep _ hj).trans (base.reg _ hj ne),
        fun j hj => (st.rest j (by omega)).trans (base.mem _ hj)⟩ st.idx
  have inc := exec_wordAdd (dst := 4) (u := a+1) (v := k) (keep 4 (by decide))
    ((keep 2 (by decide)).trans head.len) room
  rw [show k*(b+5)+6 = 2+(1+(k*(b+3+2)+2)+1) by ring]
  refine ⟨_,put.seq (run.seq inc),?_,⟨(keep _ (by decide)).trans head.one,
    (keep _ (by decide)).trans head.len⟩,⟨?_,?_⟩,?_,out,?_⟩
  · simp [Data.set,show a+1+k = a+(k+1) by omega]
  · intro j hj ne
    simp [Data.set,ne,keep j hj,base.reg j hj ne]
  · intro j hj
    exact (fr _ (by omega)).trans (base.mem _ hj)
  · change u.mem a = _
    rw [fr _ (by omega)]
    simp [e,Data.set,Data.write]
  intro j hj
  change u.mem j = _
  rw [fr _ (by omega)]
  simp [e,Data.set,Data.write,show j ≠ a by omega]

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

def emit : Block :=
  .seq (append (endpoint 7)) <| .seq (append (endpoint 5)) <|
    .seq (append reweight) (Dense.putWord 15)

/-- Return a coordinate graph, including three lengths and the vertex count.
Every repetition contributes a separate reweighted record. -/
theorem emit_spec (h : Readable G v x a q p p w s) (head : Bounds s k)
    (ptr : s.regs 4 = .inl p) (room : p+COO.width k < 2^w)
    (nn : ∀ e, 0 ≤ v e / ∑ j, v j) :
    let H := sample G _ nn x
    ∃ t, Exec w emit s t (33*k+20) ∧ slice 21 Edges.graphEnc w ⟨n,k,H⟩ t ∧
      Outside s t p (COO.width k) := by
  let H := sample G _ nn x
  have space := room
  unfold COO.width COO.height COO.weights COO.columns at space
  have pre := h.arrays
  unfold COO.height COO.weights COO.columns at pre
  have row := endpoint_cell h (by decide) (by decide) h.rows (u := G.src) (by omega) h.graph.row
  have col := endpoint_cell h (by decide) (by decide) h.cols (u := G.dst)
    (by unfold COO.columns; omega) h.graph.col
  obtain ⟨d,r1,p1,a1,h1,l1,o1,f1⟩ := append_spec head ptr
    ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩ le_rfl (by omega) row
  obtain ⟨e,r2,p2,a2,h2,l2,o2,f2⟩ := append_spec a1 p1 h1 (by omega) (by omega) col
  obtain ⟨f,r3,p3,a3,h3,l3,o3,f3⟩ := append_spec a2 p2 h2 (by omega) (by omega) (reweight_cell h)
  let u := p+(k+1)
  let z := u+(k+1)
  let y := z+(k+1)
  have last : y = p+COO.height k := by unfold y z u COO.height COO.weights COO.columns; omega
  have cap : y+1 < 2^w := by rw [last, Nat.add_assoc]; exact room
  have put := Dense.put_spec p3 a3.one ((h3.reg _ (by decide) (by decide)).trans h.vertices)
    h.fit cap
  let t := (f.write y (.inl n)).set 4 (.inl (y+1))
  have fr (i : ℕ) (ne : i ≠ y) : t.mem i = f.mem i := by simp [t,Data.write,Data.set,ne]
  have fixed : Outside s t p (COO.width k) := by
    intro i hi
    unfold COO.width at hi
    rw [fr _ (by omega),f3 _ (by unfold y z u at last; omega),
      f2 _ (by unfold y z u at last; omega),f1 _ (by unfold y z u at last; omega)]
  have valid := Edges.graph_fits H h.fit (by omega)
  refine ⟨t,?_,⟨p,?_,by omega,?_,?_,valid.2⟩,fixed⟩
  · rw [show 33*k+20 = k*(4+5)+6+(k*(4+5)+6+(k*(10+5)+6+2)) by omega]
    exact r1.seq (r2.seq (r3.seq put))
  · exact (h3.reg _ (by decide) (by decide)).trans h.out
  · change p + (H.cells ++ [Sum.inl (β := ℝ) n]).length ≤ 2^w
    rw [List.length_append,Graph.cells_length]
    simp only [List.length_singleton]; omega
  change OutputsSlice t.mem p (COO.triplesEnc.encode H.coords.triples ++ [Sum.inl n])
  apply joinSlices
  · apply joinSlices (l := indexEnc.encode (indices H.src))
      (r := indexEnc.encode (indices H.dst) ++ vectorEnc.encode (List.ofFn H.weight))
    · apply index_slice.mpr
      constructor
      · rw [fr _ (by unfold y z u; omega),f3 _ (by omega),f2 _ (by omega)]
        exact l1
      intro i
      rw [fr _ (by unfold y z u; omega),f3 _ (by omega),f2 _ (by omega)]
      exact o1 i
    rw [index_length]
    apply joinSlices
    · apply index_slice.mpr
      constructor
      · rw [fr _ (by unfold y z u; omega),f3 _ (by omega)]
        exact l2
      intro i
      rw [fr _ (by unfold y z u; omega),f3 _ (by omega)]
      exact o2 i
    rw [index_length,vector_slice]
    constructor
    · rw [fr _ (by unfold y z u; omega)]
      exact l3
    intro i
    rw [fr _ (by unfold y z u; omega)]
    exact o3 i
  rw [COO.triples_length,← last,outputsSlice_cons]
  exact ⟨by simp [t,Data.set,Data.write],fun i hi => by simp at hi⟩

end GraphAlgorithms.Graph.Sparsification.Machine
