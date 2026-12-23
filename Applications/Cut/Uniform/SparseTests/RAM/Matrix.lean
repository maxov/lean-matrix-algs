import Applications.Cut.Uniform.SparseTests.RAM.Setup

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z}

def setup : Block :=
  .seq (.op (.load 14 17)) <| .seq (.op (.alu .wordAdd 12 ![17,1])) <|
  .seq (.op (.load 15 12)) <| .seq (.op (.alu .wordAdd 12 ![12,1])) <|
  .seq (.op (.alu .wordAdd 7 ![12,15])) <| .seq (.op (.load 2 7)) <|
  .seq (.op (.alu .wordAdd 7 ![7,1])) <| .seq (.op (.alu .wordAdd 5 ![7,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.alu .wordAdd 16 ![5,2])) <|
  .seq (.op (.alu .wordAdd 6 ![16,14])) <| .seq (.op (.copy 13 16)) (.op (.copy 4 16))

def build : Block := .seq setup prepare

def last (o n m z : ℕ) := dest o m z+n+z

theorem setup_spec (one : s.regs 1 = .inl 1) (base : s.regs 17 = .inl o)
    (input : OutputsSlice s.mem o a.raw) (room : last o n m z < 2^w) :
    ∃ t, Exec w setup s t 13 ∧ Ready a o w t ∧ t.regs 13 = .inl (dest o m z) ∧
      t.regs 4 = .inl (dest o m z) ∧ t.mem = s.mem := by
  rw [Stream.raw,outputsSlice_cons] at input
  obtain ⟨hn,data⟩ := input
  obtain ⟨vec,rc⟩ := MatrixAlgorithms.split data
  rw [vector_length,show o+1+(m+1) = o+1+1+m by omega] at rc
  obtain ⟨row,col⟩ := MatrixAlgorithms.split rc
  rw [index_length,show o+1+1+m+(z+1) = rows o m+z by unfold rows; omega] at col
  obtain ⟨hm,u⟩ := vector_slice.mp vec
  obtain ⟨hz,r⟩ := index_slice.mp row
  have c := (index_slice.mp col).2
  have fit := room
  unfold last dest cols rows at fit
  have ar : rows o m < 2^w := by unfold rows; omega
  have ac : cols o m z < 2^w := by unfold cols rows; omega
  have ad : dest o m z < 2^w := by unfold dest cols rows; omega
  refine ⟨_,thenDo 12 (exec_read base hn (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 11 (exec_wordAdd (u := o) (v := 1) (by exact base) (by exact one) (by omega)) <|
    thenDo 10 (exec_read (a := o+1) rfl hm (by omega) (decide_eq_true (by omega : m < 2^w))) <|
    thenDo 9 (exec_wordAdd (u := o+1) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := o+1+1) (v := m) rfl rfl (by omega)) <|
    thenDo 7 (exec_read (a := o+1+1+m) rfl hz (by omega) (decide_eq_true (by omega : z < 2^w))) <|
    thenDo 6 (exec_wordAdd (u := o+1+1+m) (v := 1) rfl (by exact one) ar) <|
    thenDo 5 (exec_wordAdd (u := rows o m) (v := z) rfl rfl (by unfold rows; omega)) <|
    thenDo 4 (exec_wordAdd (u := rows o m+z) (v := 1) rfl (by exact one) ac) <|
    thenDo 3 (exec_wordAdd (u := cols o m z) (v := z) rfl rfl ad) <|
    thenDo 2 (exec_wordAdd (u := dest o m z) (v := n) rfl rfl (by unfold last at room; omega)) <|
    thenDo 1 (exec_copy rfl ad) (exec_copy rfl ad),
    ⟨⟨one,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,r,c,u,room⟩,rfl,rfl,rfl⟩

theorem build_spec (one : s.regs 1 = .inl 1) (base : s.regs 17 = .inl o)
    (input : OutputsSlice s.mem o a.raw) (room : last o n m z < 2^w) :
    ∃ t, Exec w build s t (4*n+32*z+24) ∧ Ready a o w t ∧
      COO.Arrays t (rows o m) (cols o m z) (dest o m z+n) a.tests ∧
      (∀ j, j < dest o m z → t.mem j = s.mem j) := by
  obtain ⟨d,init,h,cur,addr,mem⟩ := setup_spec one base input room
  obtain ⟨t,run,ht,data,rest⟩ := prepare_spec h cur addr
  rw [show 4*n+32*z+24 = 13+(4*n+32*z+11) by omega]
  exact ⟨_,init.seq run,ht,data,fun j hj => (rest j hj).trans (congrFun mem _)⟩

end
end UniformCut.SparseTests.RAM
