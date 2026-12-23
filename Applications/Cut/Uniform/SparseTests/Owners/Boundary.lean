import Applications.Cut.Uniform.SparseTests.Owners.Sizes

/-! Compute all boundary capacities directly from the packed coordinates.
The data-dependent number of entries comes from the first length word. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w v b : ℕ} {s : D} {a : Input} {u : Vec a.m}
local notation "p" => start a.n a.m a.k
local notation "z" => List.length (pairs a)

theorem Packed.indices (h : Packed w a s) :
    s.mem p = .inl z ∧ Indices s (p+1) (ids (pairs a)) ∧
      Indices s (p+1+z+1) (keys (pairs a)) := by
  obtain ⟨j,ptr,_,_,cells,_⟩ := h.coords
  have e := Sum.inl.inj (ptr.symm.trans h.ptr)
  subst j
  change OutputsSlice s.mem p (indexEnc.encode (MatrixAlgorithms.indices (ids (pairs a))) ++
    indexEnc.encode (MatrixAlgorithms.indices (keys (pairs a)))) at cells
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (s := s) cells
  rw [index_length,show p+(z+1) = p+1+z by omega] at right
  exact ⟨(index_slice.mp left).1,(index_slice.mp left).2,(index_slice.mp right).2⟩

def boundaryStart (m v b : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 18)) <|
  .seq (.op (.alu .wordAdd 7 ![18,1])) <| .seq (.op (.alu .wordAdd 5 ![7,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.const 12 (.word v))) <|
  .seq (.op (.const 4 (.word b))) <| .seq (.op (.copy 13 4)) <|
  .seq (.op (.const 14 (.word m))) (.op (.alu .wordAdd 14 ![14,17]))

def boundary (m v b : ℕ) : Block := .seq (boundaryStart m v b) (zeroScatter gatherEntry)

def sums (a : Input) (u : Vec a.m) := (RAM.stream (pairs a) u).cap

theorem boundary_spec (h : Packed w a s) (data : Holds s v u)
    (safe : p+1+z+1+z ≤ b) (endAt : b+(a.m+a.q) ≤ v) (top : v+a.m < 2^w) (room : b+(a.m+a.q) < 2^w) :
    ∃ t, Exec w (boundary a.m v b) s t (4*(a.m+a.q)+z*13+17) ∧
      Holds t b (sums a u) ∧ t.regs 13 = .inl (b+(a.m+a.q)) ∧
      t.regs 1 = .inl 1 ∧ t.regs 17 = .inl a.q ∧ t.regs 18 = .inl p ∧
      Outside s t b (a.m+a.q) := by
  obtain ⟨len,rows,cols⟩ := h.indices
  have prep : ∃ d, Exec w (boundaryStart a.m v b) s d 10 ∧ Bounds d z ∧
      d.regs 4 = .inl b ∧ d.regs 13 = .inl b ∧ d.regs 14 = .inl (a.m+a.q) ∧
      d.regs 7 = .inl (p+1) ∧ d.regs 5 = .inl (p+1+z+1) ∧ d.regs 12 = .inl v ∧
      d.regs 17 = .inl a.q ∧ d.regs 18 = .inl p ∧ d.mem = s.mem := by
    refine ⟨_,thenDo 9 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 8 (exec_read (a := p) (by exact h.ptr) len (by omega)
        (decide_eq_true (by omega : z < 2^w))) <|
      thenDo 7 (exec_wordAdd (u := p) (v := 1) (by exact h.ptr) rfl (by omega)) <|
      thenDo 6 (exec_wordAdd (u := p+1) (v := z) rfl rfl (by omega)) <|
      thenDo 5 (exec_wordAdd (u := p+1+z) (v := 1) rfl rfl (by omega)) <|
      thenDo 4 (exec_word (by omega : v < 2^w)) <|
      thenDo 3 (exec_word (by omega : b < 2^w)) <|
      thenDo 2 (exec_copy (n := b) rfl (by omega)) <|
      thenDo 1 (exec_word (by omega : a.m < 2^w))
        (exec_wordAdd (u := a.m) (v := a.q) rfl (by exact h.tests) (by omega)),
      ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,h.tests,h.ptr,rfl⟩
  obtain ⟨d,init,head,out,cur,tests,r,c,base,num,ptr,mem⟩ := prep
  obtain ⟨t,go,_,val,last,fr⟩ := gatherSum_spec (row := ids (pairs a)) (col := keys (pairs a))
    (x := u) head out cur tests r c base room (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun i => (congrFun mem _).trans (rows i)) (fun i => (congrFun mem _).trans (cols i))
    (fun i => (congrFun mem _).trans (data i))
  rw [show 4*(a.m+a.q)+z*13+17 = 10+(4*(a.m+a.q)+z*13+7) by omega]
  exact ⟨_,init.seq go,val,last,(fr.reg 1 (by decide)).trans head.one,
    (fr.reg 17 (by decide)).trans num,(fr.reg 18 (by decide)).trans ptr,
    fun j hj => (fr.mem j (by simp; omega)).trans (congrFun mem j)⟩

end UniformCut.SparseTests.Owners
