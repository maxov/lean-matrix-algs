import Algorithms.Graph.Incidence.Unit
import Algorithms.Matrix.Sparse.Compact

/-! Build a graph at an arbitrary address from three column programs.
Each program reads the shared input below the result, uses the loop
index in register 3 and returns its value in register 8. -/
noncomputable section
namespace GraphAlgorithms.Edges.Assemble
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {n m k p a q w b : ℕ} {s d : D}

structure Saved (s d : D) (p : ℕ) : Prop where
  reg : ∀ j, Protected j → j ≠ 4 → d.regs j = s.regs j
  mem : ∀ i < p, d.mem i = s.mem i

structure Cell (s : D) (w p : ℕ) (body : Block) (z : Fin k → ℕ ⊕ ℝ) (b : ℕ) : Prop where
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

def columns (left right weight : Block) : Block :=
  .seq (append left) <| .seq (append right) <| .seq (append weight) (Dense.putWord 15)

theorem columns_spec {left right weight : Block} {b₁ b₂ b₃ : ℕ}
    (H : Graph n k) (head : Bounds s k) (ptr : s.regs 4 = .inl p)
    (vertices : s.regs 15 = .inl n) (out : s.regs 21 = .inl p)
    (hn : n < 2^w) (room : p+COO.width k < 2^w)
    (row : Cell s w p left (fun i => .inl (H.src i).val) b₁)
    (col : Cell s w p right (fun i => .inl (H.dst i).val) b₂)
    (value : Cell s w p weight (fun i => .inr (H.weight i)) b₃) :
    ∃ t, Exec w (columns left right weight) s t (k*(b₁+b₂+b₃+15)+20) ∧
      slice 21 Edges.graphEnc w ⟨n,k,H⟩ t ∧ t.regs 21 = .inl p ∧ Outside s t p (COO.width k) := by
  have space := room
  unfold COO.width COO.height COO.weights COO.columns at space
  obtain ⟨d,r1,p1,a1,h1,l1,o1,f1⟩ := append_spec head ptr
    ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩ le_rfl (by omega) row
  obtain ⟨e,r2,p2,a2,h2,l2,o2,f2⟩ := append_spec a1 p1 h1 (by omega) (by omega) col
  obtain ⟨f,r3,p3,a3,h3,l3,o3,f3⟩ := append_spec a2 p2 h2 (by omega) (by omega) value
  let u := p+(k+1)
  let z := u+(k+1)
  let y := z+(k+1)
  have last : y = p+COO.height k := by unfold y z u COO.height COO.weights COO.columns; omega
  have cap : y+1 < 2^w := by rw [last, Nat.add_assoc]; exact room
  have put := Dense.put_spec p3 a3.one ((h3.reg _ (by decide) (by decide)).trans vertices)
    hn cap
  let t := (f.write y (.inl n)).set 4 (.inl (y+1))
  have fr (i : ℕ) (ne : i ≠ y) : t.mem i = f.mem i := by simp [t,Data.write,Data.set,ne]
  have fixed : Outside s t p (COO.width k) := by
    intro i hi
    unfold COO.width at hi
    rw [fr _ (by omega),f3 _ (by unfold y z u at last; omega),
      f2 _ (by unfold y z u at last; omega),f1 _ (by unfold y z u at last; omega)]
  have valid := Edges.graph_fits H hn (by omega)
  refine ⟨t,?_,⟨p,?_,by omega,?_,?_,valid.2⟩,(h3.reg _ (by decide) (by decide)).trans out,fixed⟩
  · rw [show k*(b₁+b₂+b₃+15)+20 = k*(b₁+5)+6+(k*(b₂+5)+6+(k*(b₃+5)+6+2)) by ring]
    exact r1.seq (r2.seq (r3.seq put))
  · exact (h3.reg _ (by decide) (by decide)).trans out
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

end GraphAlgorithms.Edges.Assemble
