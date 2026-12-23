import Applications.Cut.Uniform.SparseTests.Owners.Input

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

structure Slots (n m k q : ℕ) (s : D) : Prop extends Bounds s (m*(k+1)) where
  zero : s.regs 0 = .inl 0
  src : s.regs 4 = .inl 1
  dst : s.regs 5 = .inl (COO.columns m)
  table : s.regs 6 = .inl (Owners.table m)
  dim : s.regs 7 = .inl n
  row : s.regs 12 = .inl (start n m k+1)
  col : s.regs 13 = .inl (columns n m k)
  edges : s.regs 14 = .inl m
  tests : s.regs 17 = .inl q
  out : s.regs 18 = .inl (start n m k)
  width : s.regs 19 = .inl (k+1)

abbrev Live (i : Reg) := i.val < 8 ∨ 12 ≤ i.val ∧ i.val ≤ 14 ∨ 17 ≤ i.val ∧ i.val ≤ 19

theorem Slots.keep (h : Slots n m k q s) (keep : ∀ i, Live i → t.regs i = s.regs i) :
    Slots n m k q t := by
  obtain ⟨⟨a,b⟩,c,d,e,f,g,j,l,u,v,x,y⟩ := h
  constructor
  · constructor <;> rwa [keep _ (by decide)]
  all_goals rwa [keep _ (by decide)]

def setup : Block :=
  .seq Vector.header <| .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.copy 14 2)) <|
  .seq (.op (.alu .wordAdd 6 ![5,2])) <| .seq (.op (.load 7 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.load 17 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.load 19 6)) <|
  .seq (.op (.alu .wordAdd 19 ![19,1])) <| .seq (.op (.alu .wordMul 2 ![2,19])) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.load 18 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.alu .wordAdd 18 ![6,18])) <|
  .seq (.op (.alu .wordAdd 12 ![18,1])) <| .seq (.op (.alu .wordAdd 13 ![2,2])) <|
  .seq (.op (.alu .wordAdd 13 ![12,13])) <| .seq (.op (.alu .wordAdd 13 ![13,1])) <|
  .seq (.op (.copy 3 0)) (.op (.copy 16 0))

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (h : OutputsSlice s.mem 0 (enc.encode ⟨n,m,k,q,src,dst,f⟩))
    (space : Space n m k q w) :
    ∃ t, Exec w setup s t 24 ∧ Slots n m k q t ∧ DataAt src dst f t ∧
      t.regs 3 = .inl 0 ∧ t.regs 16 = .inl 0 := by
  obtain ⟨mat,size,dim,tests,levels,len⟩ := unpack (src := src) (dst := dst) (f := f) h
  have room := space.room
  have dimen := space.width
  have bound := space.tests
  unfold limit columns capacity start at room
  have addr : table m = fields m+4 ∧ fields m = COO.columns m+m ∧
      COO.columns m = m+1+1 := ⟨rfl,rfl,rfl⟩
  have z := Nat.two_pow_pos w
  have same : 2*(m*(k+1)) = m*(k+1)+m*(k+1) := two_mul _
  unfold setup
  refine ⟨_,thenDo 20 (Vector.header_spec zero size (by omega)) <|
    thenDo 19 (exec_wordAdd (u := m+1) (v := 1) rfl rfl (by omega)) <|
    thenDo 18 (exec_copy (n := m) rfl (by omega)) <|
    thenDo 17 (exec_wordAdd (u := COO.columns m) (v := m) rfl rfl (by omega)) <|
    thenDo 16 (exec_read (a := fields m) rfl dim (by omega) (decide_eq_true space.dim)) <|
    thenDo 15 (exec_wordAdd (u := fields m) (v := 1) rfl rfl (by omega)) <|
    thenDo 14 (exec_read (a := fields m+1) rfl tests (by omega) (decide_eq_true (by omega : q < 2^w))) <|
    thenDo 13 (exec_wordAdd (u := fields m+1) (v := 1) rfl rfl (by omega)) <|
    thenDo 12 (exec_read (a := fields m+2) rfl levels (by omega) (decide_eq_true (by omega : k < 2^w))) <|
    thenDo 11 (exec_wordAdd (u := k) (v := 1) rfl rfl dimen) <|
    thenDo 10 (exec_wordMul (i := m) (j := k+1) rfl rfl (by omega) dimen (by omega)) <|
    thenDo 9 (exec_wordAdd (u := fields m+2) (v := 1) rfl rfl (by omega)) <|
    thenDo 8 (exec_read (a := fields m+3) rfl len (by omega) (decide_eq_true (by omega : k*n < 2^w))) <|
    thenDo 7 (exec_wordAdd (u := fields m+3) (v := 1) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := table m) (v := k*n) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := start n m k) (v := 1) rfl rfl (by unfold start; omega)) <|
    thenDo 4 (exec_wordAdd (u := m*(k+1)) (v := m*(k+1)) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := start n m k+1) (v := capacity m k) rfl
      (by unfold capacity; rw [same]; rfl) (by unfold start capacity; omega)) <|
    thenDo 2 (exec_wordAdd (u := start n m k+1+capacity m k) (v := 1) rfl rfl
      (by unfold start capacity; omega)) <|
    thenDo 1 (exec_copy (by exact zero) z) (exec_copy (by exact zero) z),
    ⟨⟨rfl,rfl⟩,zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,rfl,rfl⟩
  exact ⟨mat.row,mat.col,mat.labels⟩

end
end UniformCut.SparseTests.Owners
