import Algorithms.Graph.Incidence.Degree

/-! Compute degrees from resident endpoints and a replacement weight
column. Register 16 points to the first field of the weight column.
Its address and the output address may be unrelated. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c p v : ℕ} {G : Graph n m} {s : D}

def degreeArgs (n m r c p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word m))) <|
  .seq (.op (.const 7 (.word r))) <| .seq (.op (.const 5 (.word c))) <|
  .seq (.op (.copy 6 16)) <| .seq (.op (.copy 12 16)) <|
  .seq (.op (.const 4 (.word p))) <| .seq (.op (.copy 13 4)) (.op (.const 14 (.word n)))

def degreeAt (n m r c p : ℕ) : Block := .seq (degreeArgs n m r c p) degreeBody

theorem degreeAt_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (base : s.regs 16 = .inl v) (data : Holds s v G.weight)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (one : 1 < 2^w)
    (room : p+n < 2^w) :
    ∃ t, ExecWithin w (degreeAt n m r c p) s t (4*n+22*m+19) ∧
      Holds t p G.degree ∧ Outside s t p n := by
  have setup : ∃ d, Exec w (degreeArgs n m r c p) s d 9 ∧ Table G G.weight w r c v v p d ∧
      d.regs 13 = .inl p ∧ d.regs 14 = .inl n ∧ d.mem = s.mem := by
    refine ⟨_,thenDo 8 (exec_word one) <| thenDo 7 (exec_word (by omega : m < 2^w)) <|
      thenDo 6 (exec_word (by omega : r < 2^w)) <| thenDo 5 (exec_word (by omega : c < 2^w)) <|
      thenDo 4 (exec_copy (n := v) (by exact base) (by omega)) <|
      thenDo 3 (exec_copy (n := v) (by exact base) (by omega)) <|
      thenDo 2 (exec_word (by omega : p < 2^w)) <|
      thenDo 1 (exec_copy (n := p) rfl (by omega)) (exec_word (by omega : n < 2^w)),
      ⟨⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,⟨rows,cols,data⟩,data,hr,hc,hv,hv,by omega⟩,rfl,rfl,rfl⟩
  obtain ⟨d,init,tab,ptr,num,mem⟩ := setup
  obtain ⟨t,go,_,out,keep⟩ := degree_spec tab ptr num room
  exact ⟨_,(init.within.seq go).mono (by omega),out,
    fun j hj => (keep j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Edges
