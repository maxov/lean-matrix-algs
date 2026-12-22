import Algorithms.Matrix.Sparse.MulVec.Kernel
import Algorithms.Matrix.Operator.Basic
import Algorithms.Matrix.Dense.Input
import Algorithms.Matrix.Sparse.Encoding

/-! Two rectangular implementations with the same calling convention.
No matrix conversion or metadata scan is needed between queries. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {m n z : ℕ}

def denseSetup : Block :=
  .seq (.op (.copy 6 4)) <| .seq (.op (.copy 12 14)) <|
  .seq (.op (.alu .wordAdd 4 ![7,1])) (.op (.alu .wordAdd 4 ![4,1]))

def dense : Block := .seq denseSetup mv

theorem dense_spec (A : Matrix (Fin m) (Fin n) ℝ) :
    Implements dense ((encList vectorEnc).encode (Dense.rows A)) A.mulVecLin
      (fun _ => m*(9*n+11)+7) := by
  intro w p q u s x h sp data vec
  obtain ⟨ha,hx,room⟩ := sp
  rw [Dense.rows_length] at ha
  have start : ∃ d, Exec w denseSetup s d 4 ∧ Bounds d n ∧ d.regs 12 = .inl m ∧
      d.regs 4 = .inl (p+2) ∧ d.regs 5 = .inl q ∧ d.regs 6 = .inl u ∧ d.mem = s.mem := by
    unfold denseSetup
    refine ⟨_,thenDo 3 (exec_copy h.dest (by omega)) <|
      thenDo 2 (exec_copy (n := m) (by exact h.rows) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := p) (v := 1) (by exact h.matrix) (by exact h.one) (by omega))
        (exec_wordAdd (u := p+1) (v := 1) rfl (by exact h.one) (by omega)),
      ⟨h.one,h.len⟩,rfl,rfl,h.source,rfl,rfl⟩
  obtain ⟨d,beginRun,bounds,nr,base,src,dest,mem⟩ := start
  obtain ⟨t,run,confined,out,_,frame⟩ := mv_spec (A := A) (x := x) bounds nr base src dest
    (by omega) hx room (fun i j => (congrFun mem _).trans ((Dense.unpack_rows data).2 i j))
    (fun i => (congrFun mem _).trans (vec i))
  have exec := beginRun.within.seq run
  exact ⟨_,exec.mono (by dsimp; omega),
    AtOps.seq beginRun.within (WritesIn.read rfl) confined,out,
    preserves exec (show saves dense from by decide),
    fun i hi => (frame i hi).trans (congrFun mem i)⟩

def sparseSetup : Block :=
  .seq (.op (.copy 12 5)) <| .seq (.op (.copy 13 4)) <| .seq (.op (.load 2 7)) <|
  .seq (.op (.alu .wordAdd 7 ![7,1])) <| .seq (.op (.alu .wordAdd 5 ![7,2])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.alu .wordAdd 6 ![5,2]))
    (.op (.alu .wordAdd 6 ![6,1]))

theorem sparseSetup_spec {p q u w : ℕ} {s : D} (h : Args s m n p q u)
    (len : s.mem p = .inl z) (ha : p+COO.height z < u)
    (hx : q < 2^w) (room : u+m < 2^w) :
    ∃ d, Exec w sparseSetup s d 8 ∧
      COO.Pointers d z (p+1) (p+COO.columns z) (p+COO.weights z) q u ∧
      d.regs 13 = .inl u ∧ d.regs 14 = .inl m ∧ d.mem = s.mem := by
  unfold COO.height COO.weights COO.columns at ha
  unfold sparseSetup
  rw [show p+COO.columns z = p+1+z+1 by unfold COO.columns; omega,
      show p+COO.weights z = p+1+z+1+z+1 by unfold COO.weights COO.columns; omega]
  refine ⟨_,thenDo 7 (exec_copy h.source (by omega)) <|
    thenDo 6 (exec_copy (n := u) (by exact h.dest) (by omega)) <|
    thenDo 5 (exec_read (a := p) (v := .inl z) (by exact h.matrix) len (by omega)
      (decide_eq_true (show z < 2^w by omega))) <|
    thenDo 4 (exec_wordAdd (u := p) (v := 1) (by exact h.matrix) (by exact h.one) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1) (v := z) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+z) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+1+z+1) (v := z) rfl rfl (by omega))
      (exec_wordAdd (u := p+1+z+1+z) (v := 1) rfl (by exact h.one) (by omega)),
    ⟨⟨h.one,rfl⟩,rfl,rfl,rfl,rfl,h.dest⟩,rfl,h.rows,rfl⟩

def sparse : Block := .seq sparseSetup COO.product

theorem sparse_spec (A : COO m n z) :
    Implements sparse (COO.triplesEnc.encode A.triples) A.matrix.mulVecLin
      (fun _ => 4*m+16*z+15) := by
  intro w p q u s x h sp data vec
  obtain ⟨ha,hx,room⟩ := sp
  rw [COO.triples_length] at ha
  obtain ⟨len,mat⟩ := COO.unpack_arrays data
  unfold COO.height COO.weights COO.columns at ha
  obtain ⟨d,beginRun,ptr,cur,nr,mem⟩ := sparseSetup_spec h len ha (by omega) room
  have arr : COO.Arrays d (p+1) (p+COO.columns z) (p+COO.weights z) A :=
    ⟨fun i => (congrFun mem _).trans (mat.row i),fun i => (congrFun mem _).trans (mat.col i),
      fun i => (congrFun mem _).trans (mat.weight i)⟩
  obtain ⟨t,run,confined,out,_,frame⟩ := COO.product_spec (x := x) ptr cur nr arr
    (fun i => (congrFun mem _).trans (vec i)) (by omega) (by unfold COO.columns; omega)
    (by unfold COO.weights COO.columns; omega) hx room
  have exec := beginRun.within.seq run.within
  exact ⟨_,exec.mono (by dsimp; omega),
    AtOps.seq beginRun.within (WritesIn.read rfl) confined,out,
    preserves exec (show saves sparse from by decide),
    fun i hi => (frame.mem i (by simp; omega)).trans (congrFun mem i)⟩

end
end MatrixAlgorithms.Operator
