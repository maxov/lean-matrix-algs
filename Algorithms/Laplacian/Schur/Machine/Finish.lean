import Algorithms.Laplacian.Schur.Machine.Stage
import Algorithms.Matrix.Elimination.Inverse
import Algorithms.Matrix.Sparse.Compact
import Algorithms.Laplacian.Schur.Query

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

def pivotEntry : Block :=
  .seq (.op (.alu .wordMul 9 ![14,3])) <| .seq (.op (.alu .wordAdd 9 ![3,9])) <|
  .seq (loadAt 8 10 6 9) <| .seq (.op (.const 9 (.rational 0))) <|
  .branch (.test .eq ![8,9]) (.op (.const 8 (.rational 1))) .skip

theorem pivots_spec (h : Bounds s n) (src : s.regs 6 = .inl p) (dim : s.regs 14 = .inl n)
    (dest : s.regs 4 = .inl q) (data : Holds s p (Dense.flat A))
    (sep : p+n*n ≤ q) (room : q+n < 2^w) :
    ∃ t, Exec w (update pivotEntry) s t (1+(n*12+2)) ∧
      Writes w (update pivotEntry) s q n ∧ Holds t q (fun i => safe (A i i)) ∧
      Keep s t ∧ Outside s t q n := by
  apply update_spec (b := 7) h dest (by omega) room.le rfl
  intro i d g
  have off := Dense.offset_lt i i
  let u := ((((d.set 9 (.inl (n*i.val))).set 9 (.inl (i.val+n*i.val))).set 10
    (.inl (p+(i.val+n*i.val)))).set 8 (.inr (A i i))).set 9 (.inr 0)
  have test : (Cond.test (M := real) .eq ![8,9]).eval w u = some (decide (A i i = 0)) := by
    simp [Cond.eval,real,model,admissible,evalTest,Fin.forall_fin_two,u,Data.set]
  have branch : ∃ t, Exec w (.branch (Cond.test (M := real) .eq ![8,9])
      (.op (.const 8 (.rational 1))) .skip) u t 2 ∧ t.regs 8 = .inr (safe (A i i)) ∧
      Frame {8} ∅ u t := by
    by_cases eq : A i i = 0
    · exact ⟨_,.branch_pos (test.trans (by simp [eq])) exec_one,
        by rw [safe,ite_eq_left eq]; rfl,Frame.set ..⟩
    exact ⟨u,.branch_neg (test.trans (by simp [eq])) .skip,by rw [safe,ite_eq_right eq]; rfl,
      fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨t,run,out,frame⟩ := branch
  have read := (g.rest _ (by omega)).trans (Dense.cell data i i)
  unfold pivotEntry
  refine ⟨_,thenDo 6 (exec_wordMul ((g.keep 14 (by decide)).trans dim) g.idx
    (by omega) (by omega) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := i.val) (v := n*i.val) (by exact g.idx) rfl (by omega)) <|
    thenDo 3 (exec_loadFieldAt (a := p) (i := i.val+n*i.val)
      (by exact (g.keep 6 (by decide)).trans src) rfl (by omega) read) <|
    thenDo 2 exec_zero run,out,(frame.reg 3 (by decide)).trans g.idx,?_,frame.mem_eq⟩
  intro j hj
  obtain ⟨_,a,b,c,_⟩ := protected_ne hj
  rw [frame.reg j a]
  simp [u,Data.set,a,b,c]

/-- Append length-prefixed safe pivots and leave register 16 at the next free cell. -/
def putPivots : Block := .seq (.op (.copy 2 14)) <| .seq (Dense.putWord 2) <|
  .seq (update pivotEntry) (.op (.alu .wordAdd 16 ![4,14]))

theorem putPivots_spec (one : s.regs 1 = .inl 1) (src : s.regs 6 = .inl p)
    (dim : s.regs 14 = .inl n) (dest : s.regs 4 = .inl q) (data : Holds s p (Dense.flat A))
    (sep : p+n*n ≤ q) (room : q+1+n < 2^w) :
    ∃ t, Exec w putPivots s t (1+(2+((1+(n*12+2))+1))) ∧ t.regs 2 = .inl n ∧
      t.regs 16 = .inl (q+1+n) ∧ OutputsSlice t.mem q (vectorEnc.encode (List.ofFn fun i => safe (A i i))) ∧
      Outside s t q (n+1) := by
  have set := exec_copy (dst := 2) dim (by omega : n < 2^w)
  have put := Dense.put_spec (s := s.set 2 (.inl n)) (src := 2) (v := n) (p := q)
    dest one rfl (by omega : n < 2^w) (by omega)
  let d := ((s.set 2 (.inl n)).write q (.inl n)).set 4 (.inl (q+1))
  have mat : Holds d p (Dense.flat A) := by
    intro i; simp [d,Data.set,Data.write,show p+i.val ≠ q by omega,data i]
  obtain ⟨e,run,_,arr,keep,mem⟩ := pivots_spec (s := d) ⟨one,rfl⟩ src dim (q := q+1) rfl mat
    (by omega) room
  have step := exec_wordAdd (dst := 16) (u := q+1) ((keep 4 (by decide)).trans rfl)
    ((keep 14 (by decide)).trans dim) room
  refine ⟨_,set.seq (put.seq (run.seq step)),(keep 2 (by decide)).trans rfl,rfl,
    vector_slice.mpr ⟨?_,arr⟩,?_⟩
  · change e.mem _ = _
    rw [mem _ (by omega)]
    simp [d,Data.write,Data.set]
  · intro j hj
    change e.mem _ = _
    rw [mem _ (by omega)]
    simp [d,Data.write,Data.set,show j ≠ q by omega]

def packFactor : Block := .seq (.op (.copy 4 7)) <| .seq (.op (.copy 2 16)) <|
  .seq COO.compact putPivots

abbrev packFactorTime (n z : ℕ) := 1+(1+((14*z+15)+(1+(2+((1+(n*12+2))+1)))))

/-- A factor in the usual contiguous operator representation. The result
pointer follows the factor, independent of the capacity reserved during setup. -/
structure Prepared (p : ℕ) (F : Factor n) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  dim : s.regs 14 = .inl n
  ptr : s.regs 7 = .inl p
  next : s.regs 16 = .inl (p+(cells F.ops F.pivot).length)
  stored : OutputsSlice s.mem p (cells F.ops F.pivot)

theorem packFactor_spec (net : Network A) (h : Live p (raw A) s) (zero : s.regs 0 = .inl 0)
    (ptr : s.regs 7 = .inl (finish p n)) (room : limit p n < 2^w) :
    ∃ t, Exec w packFactor s t (packFactorTime n (raw A).ops.length) ∧ Prepared (finish p n) (packed net) t ∧
      t.regs 15 = s.regs 15 ∧ (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  let z := (raw A).ops.length
  have cap : z ≤ n*n := packed_length net
  have mid : finish p n = p+n*n+n*n+n := rfl
  have dest : vals p n = finish p n+1+n*n+1+n*n+1 := rfl
  have last : limit p n = vals p n+n*n+1+n := rfl
  have a := exec_copy (dst := 4) ptr (by omega : finish p n < 2^w)
  have b := exec_copy (s := s.set 4 (.inl (finish p n))) (a := 16) (dst := 2)
    (n := z) h.table.count (by omega : z < 2^w)
  let d := (s.set 4 (.inl (finish p n))).set 2 (.inl z)
  have mat : COO.Arrays d (finish p n+1) (cols p n) (vals p n) (entries (raw A).ops) :=
    ⟨h.table.data.row,h.table.data.col,h.table.data.weight⟩
  have c : cols p n = finish p n+1+n*n+1 := rfl
  obtain ⟨e,compact,toPivot,triples,keep,frame⟩ := COO.compact_spec (s := d) (z := z)
    ⟨h.ptr.one,rfl⟩ rfl h.ptr.input h.ptr.value mat (by omega) (by omega) (by omega)
    (by omega : vals p n+z < 2^w) (by omega)
  have high : finish p n+COO.height z+1+n ≤ limit p n := by
    unfold COO.height COO.weights COO.columns; omega
  have stored : Holds e p (Dense.flat (raw A).mat) :=
    fun i => (frame _ (by omega)).trans (h.mat i)
  obtain ⟨t,write,num,out,pivots,mem⟩ := putPivots_spec
    ((keep 1 (by decide) (by decide)).trans h.ptr.one)
    ((keep 6 (by decide) (by decide)).trans h.ptr.src)
    ((keep 14 (by decide) (by decide)).trans h.ptr.dim) toPivot stored (by omega)
    (by omega : finish p n+COO.height z+1+n < 2^w)
  have run : Exec w packFactor s t (packFactorTime n z) := a.seq (b.seq (compact.seq write))
  refine ⟨_,run,⟨⟨(Frame.saved run.within 1 (by decide)).trans h.ptr.one,num⟩,
    (Frame.saved run.within 0 (by decide)).trans zero,(Frame.saved run.within 14 (by decide)).trans h.ptr.dim,
    (Frame.saved run.within 7 (by decide)).trans ptr,?_,?_⟩,Frame.saved run.within 15 (by decide),?_⟩
  · rw [cells_length,out]
    change Sum.inl (finish p n+COO.height z+1+n) = Sum.inl (finish p n+(3*z+n+4))
    congr 1
    unfold COO.height COO.weights COO.columns; omega
  · apply joinSlices (l := COO.triplesEnc.encode (entries (raw A).ops).triples)
      (r := vectorEnc.encode (List.ofFn (packed net).pivot))
    · apply keepSlice triples
      intro i hi
      rw [COO.triples_length] at hi
      exact mem _ (Or.inl (Nat.add_lt_add_left hi _))
    rw [COO.triples_length]
    exact pivots
  · intro j hj
    exact (mem j (by omega)).trans (frame j (by omega))

end
end GraphAlgorithms.Schur.Machine
