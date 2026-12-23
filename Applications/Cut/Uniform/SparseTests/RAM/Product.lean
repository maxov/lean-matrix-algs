import Algorithms.Matrix.Sparse.MulVec.Kernel
import Applications.Cut.Uniform.SparseTests.RAM.Matrix
import Algorithms.Matrix.Elimination.Inverse

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

variable {a : Stream n m z} {p q r c v : ℕ}

structure Result (x : Vec n) (p : ℕ) (s : D) : Prop extends Bounds s n where
  ret : s.regs 21 = .inl p
  out : s.regs 4 = .inl (p+1)
  lenCell : s.mem p = .inl n
  data : Holds s (p+1) x

/-- The input vector starts at register 18. Emit the length as well as
the product. The next pass overwrites this product in place. -/
def multiply : Block :=
  .seq (.op (.alu .wordAdd 21 ![6,2])) <| .seq (.op (.store 21 14)) <|
  .seq (.op (.alu .wordAdd 4 ![21,1])) <| .seq (.op (.copy 13 4)) <|
  .seq (.op (.copy 12 18)) <| .seq COO.product (.op (.copy 2 14))

theorem multiply_spec {A : COO n m z} {x : Vec m} (head : Bounds s z)
    (row : s.regs 7 = .inl r) (col : s.regs 5 = .inl c)
    (weight : s.regs 6 = .inl v) (vec : s.regs 18 = .inl q) (len : s.regs 14 = .inl n)
    (data : COO.Arrays s r c v A) (hx : Holds s q x)
    (hr : r+z ≤ v+z) (hc : c+z ≤ v+z) (hq : q+m ≤ v+z) (fit : v+z+1+n < 2^w) :
    ∃ t, Exec w multiply s t (4*n+16*z+13) ∧ Result (A.matrix *ᵥ x) (v+z) t ∧
      (∀ j, j < v+z → t.mem j = s.mem j) := by
  have endPtr := exec_wordAdd (dst := 21) weight head.len (by omega : v+z < 2^w)
  let d := s.set 21 (.inl (v+z))
  have wr := Exec.store (k := w) (x := d) (addr := 21) (src := 14) (a := v+z)
    (by simpa [d,Data.set,address] using show v+z < 2^w by omega)
    (by change admissible w (s.regs 14) = true; rw [len]; exact decide_eq_true (by omega : n < 2^w))
  rw [show d.regs 14 = .inl n from len] at wr
  let e := d.write (v+z) (.inl n)
  have old (j) (hj : j < v+z) : e.mem j = s.mem j := Function.update_of_ne hj.ne _ _
  let f := ((e.set 4 (.inl (v+z+1))).set 13 (.inl (v+z+1))).set 12 (.inl q)
  have mat : COO.Arrays f r c v A :=
    ⟨fun i => (old _ (by omega)).trans (data.row i),
     fun i => (old _ (by omega)).trans (data.col i),
     fun i => (old _ (by omega)).trans (data.weight i)⟩
  obtain ⟨t,run,_,out,_,fr⟩ := COO.product_spec (s := f) (x := x) (p := v+z+1) (q := q)
    ⟨⟨head.one,head.len⟩,row,col,weight,rfl,rfl⟩ rfl len mat
    (fun i => (old _ (by omega)).trans (hx i)) (by omega) (by omega) (by omega) (by omega) fit
  have finish := exec_copy (dst := 2) ((fr.reg 14 (by decide)).trans len) (by omega : n < 2^w)
  rw [show 4*n+16*z+13 = 1+(1+(1+(1+(1+(4*n+16*z+7+1))))) by omega]
  refine ⟨_,endPtr.seq (wr.seq <| thenDo (1+(1+(4*n+16*z+7+1)))
    (exec_wordAdd (u := v+z) (v := 1) rfl (by exact head.one) (by omega)) <|
    thenDo (1+(4*n+16*z+7+1)) (exec_copy (n := v+z+1) rfl (by omega)) <|
    thenDo (4*n+16*z+7+1) (exec_copy (n := q) (by exact vec) (by omega)) (run.seq finish)),
    ⟨⟨(fr.reg 1 (by decide)).trans head.one,rfl⟩,fr.reg 21 (by decide),fr.reg 4 (by decide),
      (fr.mem _ (by simp)).trans (Function.update_self ..),out⟩,
    fun j hj => (fr.mem _ (by simp; omega)).trans (old j hj)⟩

end
end UniformCut.SparseTests.RAM
