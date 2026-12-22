import Algorithms.Matrix.RowMajor.Output
import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Matrix.Core.Copy

/-! Compact sparse arrays in place after the number of stored entries
becomes known. Empty arrays still receive all three length headers. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {n m z p c v w : ℕ} {s : D} {A : COO m n z}

def next : Block := .op (.alu .wordAdd 4 ![4,2])

def appendArray (src : Reg) : Block :=
  .seq (Dense.putWord 2) (.seq (copy src) next)

theorem appendArray_spec {src : Reg} {x : Fin z → ℕ ⊕ ℝ}
    (h : Bounds s z) (dst : s.regs 4 = .inl p) (source : s.regs src = .inl c)
    (live : Protected src) (ne : src ≠ 4) (safe : p+1 ≤ c) (fit : c+z < 2^w)
    (data : ∀ i : Fin z, s.mem (c+i.val) = x i) (valid : ∀ i, admissible w (x i) = true) :
    ∃ t, Exec w (appendArray src) s t (2+((1+(z*7+2))+1)) ∧ t.regs 4 = .inl (p+(z+1)) ∧
      t.mem p = .inl z ∧ (∀ i : Fin z, t.mem (p+1+i.val) = x i) ∧
      (∀ j, Protected j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t p (z+1) := by
  have head := Dense.put_spec dst h.one h.len (by omega : z < 2^w) (by omega)
  let d := (s.write p (.inl z)).set 4 (.inl (p+1))
  have read : ∀ i : Fin z, d.mem (c+i.val) = x i := by
    intro i
    simp [d,Data.set,Data.write,show c+i.val ≠ p by omega,data i]
  have ptr : d.regs src = .inl c := by simp [d,Data.set,Data.write,ne,source]
  obtain ⟨u,run,_,out,keep,mem⟩ := copy_spec (s := d) (n := z) (p := p+1) ⟨h.one,h.len⟩
    rfl ptr live (by omega : z < 2^w) (by omega) fit.le (Or.inr safe) read valid
  have step := exec_wordAdd (dst := 4) (u := p+1) (v := z) ((keep 4 (by decide)).trans rfl)
    ((keep 2 (by decide)).trans h.len) (by omega : p+1+z < 2^w)
  refine ⟨_,head.seq (run.seq step),?_,?_,out,?_,?_⟩
  · simp [Data.set,show p+1+z = p+(z+1) by omega]
  · change u.mem p = _
    rw [mem _ (by omega)]
    simp [d,Data.set,Data.write]
  · intro j hj nj
    simp [Data.set,keep j hj,d,Data.write,nj]
  · intro j hj
    change u.mem j = _
    rw [mem _ (by omega)]
    simp [d,Data.set,Data.write,show j ≠ p by omega]

def compact : Block := .seq (Dense.putWord 2) <| .seq next <|
  .seq (appendArray 13) (appendArray 20)

theorem compact_spec (h : Bounds s z) (dst : s.regs 4 = .inl p)
    (col : s.regs 13 = .inl c) (val : s.regs 20 = .inl v)
    (data : Arrays s (p+1) c v A) (hc : p+1+z < c) (hv : c+z ≤ v)
    (space : p+1+z+1+z+1 ≤ v)
    (fit : v+z < 2^w) (bound : n < 2^w) :
    ∃ t, Exec w compact s t (14*z+15) ∧ t.regs 4 = .inl (p+height z) ∧
      OutputsSlice t.mem p (triplesEnc.encode A.triples) ∧
      (∀ j, Protected j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t p (height z) := by
  have head := Dense.put_spec dst h.one h.len (by omega : z < 2^w) (by omega)
  have step := exec_wordAdd (x := (s.write p (.inl z)).set 4 (.inl (p+1))) (dst := 4)
    (a := 4) (b := 2) (u := p+1) (v := z) rfl h.len (by omega : p+1+z < 2^w)
  let q := p+1+z
  let d := ((s.write p (.inl z)).set 4 (.inl (p+1))).set 4 (.inl q)
  have rest (j : ℕ) (ne : j ≠ p) : d.mem j = s.mem j := by simp [d,Data.set,Data.write,ne]
  have hd : Bounds d z := ⟨h.one,h.len⟩
  obtain ⟨e,left,ptr,len,cols,keep,frame⟩ := appendArray_spec (p := q) (c := c)
    (x := fun i => .inl (A.col i).val) hd rfl (src := 13) col (by decide) (by decide)
    hc (by omega : c+z < 2^w) (fun i => (rest _ (by omega)).trans (data.col i))
    (fun i => decide_eq_true ((A.col i).isLt.trans bound))
  have he : Bounds e z :=
    ⟨(keep 1 (by decide) (by decide)).trans h.one,(keep 2 (by decide) (by decide)).trans h.len⟩
  obtain ⟨t,right,last,num,vals,saved,mem⟩ := appendArray_spec
    (x := fun i => .inr (A.value i)) he ptr ((keep 20 (by decide) (by decide)).trans val)
    (by decide) (by decide) (by omega) fit
    (fun i => (frame _ (by omega)).trans ((rest _ (by omega)).trans (data.weight i))) (fun _ => rfl)
  have eq : q+(z+1)+(z+1) = p+height z := by unfold q height weights columns; omega
  rw [eq] at last
  refine ⟨t,?_,last,?_,?_,?_⟩
  · rw [show 14*z+15 = 2+(1+((2+((1+(z*7+2))+1))+(2+((1+(z*7+2))+1)))) by omega]
    exact head.seq (step.seq (left.seq right))
  · apply joinSlices (l := indexEnc.encode (indices A.row))
      (r := indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value))
    · apply index_slice.mpr
      constructor
      · rw [mem _ (by unfold q; omega),frame _ (by unfold q; omega)]
        simp [d,Data.set,Data.write]
      · intro i
        rw [mem _ (by unfold q; omega),frame _ (by unfold q; omega),rest _ (by omega)]
        exact data.row i
    rw [index_length,show p+(z+1) = q by unfold q; omega]
    apply joinSlices
    · exact index_slice.mpr ⟨(mem _ (by omega)).trans len,
        fun i => (mem _ (by omega)).trans (cols i)⟩
    rw [index_length]
    exact vector_slice.mpr ⟨num,vals⟩
  · intro j hj ne
    rw [saved j hj ne,keep j hj ne]
    simp [d,Data.set,Data.write,ne]
  · intro j hj
    rw [← eq] at hj
    exact (mem _ (by unfold q at *; omega)).trans
      ((frame _ (by unfold q at *; omega)).trans (rest _ (by unfold q at *; omega)))

end
end MatrixAlgorithms.COO
