import Applications.Cut.Uniform.SparseTests.Owners.Loop

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

variable {l : Pairs m q}

def pack : Block := .seq (.seq (.op (.copy 2 16)) <| .seq (.op (.copy 4 18)) <|
  .seq (Dense.putWord 2) COO.next) (COO.appendArray 13)

abbrev outputEnc := encProd indexEnc indexEnc

def result (l : Pairs m q) := (indices (ids l),indices (keys l))

theorem pack_spec (h : Slots n m k q s) (data : Stored n k l s)
    (cap : l.length ≤ capacity m k) (space : Space n m k q w) :
    ∃ t, Exec w pack s t (7*l.length+11) ∧ slice 18 outputEnc w (result l) t ∧
      t.regs 18 = .inl (start n m k) ∧
      ∀ j, j < start n m k ∨ limit n m k ≤ j → t.mem j = s.mem j := by
  let p := start n m k
  let c := columns n m k
  have sep : c = p+1+capacity m k+1 := rfl
  have room : c+capacity m k < 2^w := space.room
  have bound := space.tests
  have fit : l.length < 2^w := by omega
  have prep : ∃ d, Exec w (show Block from .seq (.op (.copy 2 16)) <|
      .seq (.op (.copy 4 18)) <| .seq (Dense.putWord 2) COO.next) s d 5 ∧
      Bounds d l.length ∧ d.regs 4 = .inl (p+1+l.length) ∧ d.regs 13 = .inl c ∧
      d.regs 18 = .inl p ∧ d.mem p = .inl l.length ∧ ∀ i ≠ p, d.mem i = s.mem i := by
    refine ⟨_,thenDo 4 (exec_copy data.count fit) <|
      thenDo 3 (exec_copy (n := p) (by exact h.out) (by omega)) <|
      thenDo 1 (Dense.put_spec (p := p) (v := l.length) rfl (by exact h.one) rfl fit (by omega))
        (exec_wordAdd (u := p+1) (v := l.length) rfl rfl (by omega)),
      ⟨h.one,rfl⟩,rfl,h.col,h.out,by simp [Data.set,Data.write],?_⟩
    intro i hi
    simp [Data.set,Data.write,hi]
  obtain ⟨d,startup,hdr,ptr,col,ret,len,mem⟩ := prep
  obtain ⟨t,run,_,num,cols,keep,rest⟩ := COO.appendArray_spec
    (x := fun i => .inl (keys l i).val) hdr ptr col (by decide) (by decide) (by omega)
    (by omega : c+l.length < 2^w)
    (fun i => (mem _ (by omega)).trans (data.cols i))
    (fun i => decide_eq_true ((keys l i).isLt.trans (by omega)))
  have valid {r : ℕ} (a : Fin l.length → Fin r) (lt : r < 2^w) :
      ∀ v ∈ indexEnc.encode (indices a), admissible w v = true := by
    rw [index_cells]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact decide_eq_true fit
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact decide_eq_true ((a i).isLt.trans lt)
  rw [show 7*l.length+11 = 5+(2+((1+(l.length*7+2))+1)) by omega]
  refine ⟨_,startup.seq run,⟨p,(keep 18 (by decide) (by decide)).trans ret,by omega,?_,?_,?_⟩,(keep 18 (by decide) (by decide)).trans ret,?_⟩
  · change p+(indexEnc.encode (indices (ids l)) ++ indexEnc.encode (indices (keys l))).length ≤ _
    rw [List.length_append,index_length,index_length]
    omega
  · apply joinSlices (l := indexEnc.encode (indices (ids l))) (r := indexEnc.encode (indices (keys l)))
    · exact index_slice.mpr ⟨(rest _ (by omega)).trans len,fun i =>
        (rest _ (by omega)).trans ((mem _ (by omega)).trans (data.rows i))⟩
    rw [index_length,show p+(l.length+1) = p+1+l.length by omega]
    exact index_slice.mpr ⟨num,cols⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (valid (ids l) bound v) (valid (keys l) (by omega) v)
  intro j hj
  change j < p ∨ c+capacity m k ≤ j at hj
  exact (rest _ (by omega)).trans (mem _ (by omega))

end
end UniformCut.SparseTests.Owners
