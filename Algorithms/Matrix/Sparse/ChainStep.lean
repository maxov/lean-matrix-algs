import Algorithms.Matrix.Sparse.MulVec.Kernel
import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Matrix.Core.Copy
import Algorithms.Machine.Memory.Scratch

/-! Apply one square COO matrix at a moving pointer. The input vector
is updated in place using a single separate scratch vector. -/
noncomputable section
namespace MatrixAlgorithms.COO.Chain
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {s t : D} {p q r n z w : ℕ} {x : Vec n} {A : COO n n z}

structure Header (n p q r : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  rows : s.regs 14 = .inl n
  cur : s.regs 15 = .inl p
  vec : s.regs 12 = .inl q
  scratch : s.regs 16 = .inl r

def advance : Block :=
  .seq (.op (.load 2 15)) <| .seq (.op (.alu .wordAdd 7 ![15,1])) <|
  .seq (.op (.alu .wordAdd 5 ![7,2])) <| .seq (.op (.alu .wordAdd 5 ![5,1])) <|
  .seq (.op (.alu .wordAdd 6 ![5,2])) <| .seq (.op (.alu .wordAdd 6 ![6,1])) <|
  .seq (.op (.alu .wordAdd 15 ![6,2])) <| .seq (.op (.copy 4 16)) (.op (.copy 13 16))

theorem advance_spec (h : Header n p q r s) (num : s.mem p = .inl z)
    (le : p+height z ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w advance s t 9 ∧ Header n (p+height z) q r t ∧
      Pointers t z (p+1) (p+columns z) (p+weights z) q r ∧ t.regs 13 = .inl r ∧ t.mem = s.mem := by
  have c : p+1+z+1 = p+columns z := by unfold columns; omega
  have v : p+columns z+z+1 = p+weights z := by unfold weights; omega
  have last : p+weights z+z = p+height z := by unfold height; omega
  unfold advance
  refine ⟨_,thenDo 8 (exec_read h.cur num (by omega) (decide_eq_true (by omega : z < 2^w))) <|
    thenDo 7 (exec_wordAdd (u := p) (v := 1) (by exact h.cur) (by exact h.one) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := p+1) (v := z) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := p+1+z) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := p+1+z+1) (v := z) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1+z+1+z) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+z+1+z+1) (v := z) rfl rfl (by omega)) <|
    thenDo 1 (exec_copy (n := r) (by exact h.scratch) (by omega))
      (exec_copy (n := r) (by exact h.scratch) (by omega)),?_,?_,rfl,rfl⟩
  · exact ⟨h.one,h.rows,congrArg Sum.inl (by rw [c,v,last]),h.vec,h.scratch⟩
  exact ⟨⟨h.one,rfl⟩,rfl,congrArg Sum.inl c,congrArg Sum.inl (by rw [c,v]),h.vec,rfl⟩

def restore : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 12)) (Kernel.copy 16)

def step : Block := .seq advance (.seq product restore)

theorem step_spec (h : Header n p q r s) (mat : OutputsSlice s.mem p (triplesEnc.encode A.triples))
    (vec : Holds s q x) (lo : q+n ≤ p) (hi : p+height z ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w step s t (11*n+16*z+21) ∧ Header n (p+height z) q r t ∧
      Holds t q (A.matrix.mulVec x) ∧
      ∀ j, (j < q ∨ q+n ≤ j) → (j < r ∨ r+n ≤ j) → t.mem j = s.mem j := by
  obtain ⟨num,arr⟩ := unpack_arrays mat
  obtain ⟨d,start,h',ptr,cur,mem⟩ := advance_spec h num hi room
  have data : Arrays d (p+1) (p+columns z) (p+weights z) A :=
    ⟨fun i => (congrFun mem _).trans (arr.row i),fun i => (congrFun mem _).trans (arr.col i),
      fun i => (congrFun mem _).trans (arr.weight i)⟩
  have le : p+1+z ≤ r ∧ p+columns z+z ≤ r ∧ p+weights z+z ≤ r := by
    unfold height weights columns at *
    omega
  obtain ⟨u,mul,_,out,_,fr⟩ := product_spec (x := x) ptr cur h'.rows data
    (fun i => (congrFun mem _).trans (vec i)) le.1 le.2.1 le.2.2 (by omega) room
  have len := exec_copy (dst := 2) ((fr.reg 14 (by decide)).trans h'.rows) (by omega : n < 2^w)
  have dst := exec_copy (s := u.set 2 (.inl n)) (a := 12) (dst := 4)
    ((fr.reg 12 (by decide)).trans h'.vec) (by omega : q < 2^w)
  let v := (u.set 2 (.inl n)).set 4 (.inl q)
  obtain ⟨t,copy,_,res,_,keep⟩ := copy_spec (s := v) (src := 16)
    (z := fun i => .inr (A.matrix.mulVec x i)) (p := q) (q := r)
    ⟨(fr.reg 1 (by decide)).trans h'.one,rfl⟩ rfl ((fr.reg 16 (by decide)).trans h'.scratch)
    (by decide) (by omega : n < 2^w) (by omega) room.le (.inr (by omega)) (fun i => out i) (fun _ => rfl)
  have go : Exec w (.seq product restore) d t (4*n+16*z+7+(1+(1+(1+(n*7+2))))) :=
    mul.seq (len.seq (dst.seq copy))
  refine ⟨t,?_,⟨(Frame.saved go.within 1 (by decide)).trans h'.one,
    (Frame.saved go.within 14 (by decide)).trans h'.rows,(Frame.saved go.within 15 (by decide)).trans h'.cur,
    (Frame.saved go.within 12 (by decide)).trans h'.vec,(Frame.saved go.within 16 (by decide)).trans h'.scratch⟩,
    res,fun j a b => (keep j a).trans ((fr.mem j (by simp; omega)).trans (congrFun mem j))⟩
  rw [show 11*n+16*z+21 = 9+(4*n+16*z+7+(1+(1+(1+(n*7+2))))) by omega]
  exact start.seq go

end MatrixAlgorithms.COO.Chain
