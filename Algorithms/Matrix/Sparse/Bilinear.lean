import Algorithms.Matrix.Sparse.MulVec.Kernel
import Algorithms.Matrix.Operator.Bilinear
import Algorithms.Matrix.Sparse.Layout

/-! Coordinate-list bilinear forms. The program reads only the requested
entries of x, and visits y once regardless of the number of duplicates. -/
namespace MatrixAlgorithms.Bilinear
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def sparseSetup : Block :=
  .seq COO.prepare <|
  .seq (.op (.alu .wordAdd 17 ![16,1])) <| .seq (.op (.alu .wordAdd 4 ![17,14]))
  (.op (.alu .wordAdd 13 ![4,0]))

def sparseMV : Block :=
  .seq sparseSetup <| .seq COO.product <| .seq (.op (.alu .wordAdd 2 ![14,0])) <|
  .seq (.op (.alu .wordAdd 5 ![4,0])) (.op (.alu .wordAdd 4 ![17,0]))

def sparseImage (a : COO.Input) := a.A.matrix.mulVec a.x
def sparseCost (a : COO.Input) := 4*a.m + 16*a.z + 27
def sparseRows (a : COO.Input) := a.m

private theorem setup_spec {w : ℕ} {s : D} (a : COO.Input)
    (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl a.z)
    (hm : s.mem (COO.height a.z) = .inl a.m) (hn : s.mem (COO.width a.z) = .inl a.n)
    (fit : COO.size a+1+a.m < 2^w) :
    ∃ t, Exec w sparseSetup s t 17 ∧
      COO.Pointers t a.z 1 (COO.columns a.z) (COO.weights a.z)
        (COO.width a.z+1) (COO.size a+1+a.m) ∧
      t.regs 13 = .inl (COO.size a+1+a.m) ∧ t.regs 14 = .inl a.m ∧
      t.regs 0 = .inl 0 ∧ t.regs 17 = .inl (COO.size a+1) ∧ t.mem = s.mem := by
  obtain ⟨d, start, h, mem⟩ := COO.prepare_spec a zero num hm hn fit
  unfold sparseSetup
  refine ⟨_, thenDo 3 start <|
    thenDo 2 (exec_wordAdd (u := COO.size a) (v := 1) h.endPtr h.one (by omega)) <|
    thenDo 1 (exec_wordAdd (u := COO.size a+1) (v := a.m) rfl (by exact h.rows) fit)
      (exec_wordAdd (u := COO.size a+1+a.m) (v := 0) rfl (by exact h.zero) fit),
    ⟨⟨h.one,h.len⟩,h.row,h.col,h.val,h.vec,rfl⟩,rfl,h.rows,h.zero,rfl,mem⟩

theorem sparse_spec : MatVec (rows := sparseRows) COO.enc sparseMV sparseImage sparseCost := by
  intro a w s zero stored room
  unfold dest sparseRows at *
  rw [COO.length] at room ⊢
  obtain ⟨num, mat, hm, hn, x⟩ := COO.unpack (a := a) stored
  obtain ⟨d, start, ptr, cur, rows, z, yp, mem⟩ := setup_spec a zero num hm hn
    (by omega : COO.size a+1+a.m < 2^w)
  have data : COO.Arrays d 1 (COO.columns a.z) (COO.weights a.z) a.A := by
    exact ⟨fun i => (congrFun mem _).trans (mat.row i),
      fun i => (congrFun mem _).trans (mat.col i),
      fun i => (congrFun mem _).trans (mat.weight i)⟩
  have size : COO.size a = COO.width a.z+1+a.n := rfl
  have hv : COO.weights a.z+a.z < COO.size a := by unfold COO.width COO.height at size; omega
  have hc : COO.columns a.z+a.z < COO.size a := by unfold COO.weights at hv; omega
  have hr : 1+a.z < COO.size a := by unfold COO.columns at hc; omega
  obtain ⟨t, run, _, saved, _, frame⟩ := COO.product_spec (x := a.x) ptr cur rows data
    (fun i => (congrFun mem _).trans (x i)) (by omega) (by omega) (by omega) (by omega) room
  have zero := (frame.reg 0 (by decide)).trans z
  have one := (frame.reg 1 (by decide)).trans ptr.one
  have finish := (exec_wordAdd (dst := 2) ((frame.reg 14 (by decide)).trans rows)
    zero (by omega : a.m+0 < 2^w)).seq
    ((exec_wordAdd (dst := 5) (a := 4) (b := 0) (u := COO.size a+1+a.m) (v := 0)
      (by exact (frame.reg 4 (by decide)).trans ptr.dest) (by exact zero) (by omega)).seq
    (exec_wordAdd (dst := 4) (a := 17) (b := 0) (u := COO.size a+1) (v := 0)
      (by exact (frame.reg 17 (by decide)).trans yp) (by exact zero) (by omega)))
  exact ⟨_, (start.within.seq (run.within.seq finish.within)).mono (by unfold sparseCost; omega),
    ⟨one,rfl⟩, rfl, rfl, saved, fun i hi => (frame.mem _ (by simp; omega)).trans (congrFun mem i)⟩

theorem sparse_linear :
    UniformComputableInO (enc COO.enc sparseRows) encReal (target sparseImage)
      (fun b => b.a.m + b.a.z) (· + 1)
      (fun b w => Cslib.WordRAM.logWidth 8 (dest COO.enc sparseRows b.a) ≤ w) := by
  apply work (c := 33) sparse_spec (by decide) (by decide)
  intro b
  unfold sparseCost sparseRows
  omega

end
end MatrixAlgorithms.Bilinear
