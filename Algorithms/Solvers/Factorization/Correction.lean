import Algorithms.Solvers.Factorization.Pass
import Algorithms.Matrix.Vector.Pointwise

/-! In-place application of Bᵀ D⁻¹ B. Only the vector changes. The pivot
array follows the weights and has a length prefix. Even a zero pivot
uses a checked path implementing the total field quotient. -/
namespace MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {n z r c v p w : ℕ} {s : D} {x d : Vec n}

private def toPivots : Block :=
  .seq (.op (.copy 12 2)) <| .seq (.op (.copy 2 14)) <| .seq (.op (.copy 13 5)) <|
  .seq (.op (.alu .wordAdd 5 ![6,12])) (.op (.alu .wordAdd 5 ![5,1]))

private def toTranspose : Block :=
  .seq (.op (.copy 5 7)) <| .seq (.op (.copy 7 13)) <|
  .seq (.op (.copy 2 12)) (.op (.copy 12 4))

def pivots : Block := .seq toPivots <| .seq
  (update (.seq (pair 4) (checkedDiv 8 9 10))) toTranspose

theorem pivots_spec (ptr : COO.Pointers s z r c v p p) (dim : s.regs 14 = .inl n)
    (diag : Holds s (v+z+1) d) (data : Holds s p x)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z+1+n ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w pivots s t (13*n+12) ∧ Writes w pivots s p n ∧
      Holds t p (divide d x) ∧ COO.Pointers t z c r v p p ∧ Outside s t p n := by
  have init : ∃ a, Exec w toPivots s a 5 ∧ Bounds a n ∧ a.regs 4 = .inl p ∧
      a.regs 5 = .inl (v+z+1) ∧ a.regs 6 = .inl v ∧ a.regs 7 = .inl r ∧
      a.regs 12 = .inl z ∧ a.regs 13 = .inl c ∧ a.mem = s.mem := by
    unfold toPivots
    refine ⟨_,thenDo 4 (exec_copy ptr.len (by omega)) <|
      thenDo 3 (exec_copy (n := n) (by exact dim) (by omega)) <|
      thenDo 2 (exec_copy (n := c) (by exact ptr.cols) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := v) (v := z) (by exact ptr.weights) rfl (by omega))
        (exec_wordAdd (u := v+z) (v := 1) rfl (by exact ptr.one) (by omega)),
      ⟨ptr.one,rfl⟩,ptr.dest,rfl,ptr.weights,ptr.rows,rfl,rfl,rfl⟩
  obtain ⟨a,start,head,base,dt,wt,rows,count,cols,mem⟩ := init
  obtain ⟨b,run,writes,out,keep,rest⟩ := zip_spec Kernel.divide head base dt base (by decide)
    room.le (by omega) room.le (by omega) (by omega) (by omega)
    (x := x) (y := d) (fun i => (congrFun mem _).trans (data i))
    (fun i => (congrFun mem _).trans (diag i))
  have endPtr := (keep 4 (by decide)).trans base
  have finish : ∃ t, Exec w toTranspose b t 4 ∧ COO.Pointers t z c r v p p ∧ t.mem = b.mem := by
    unfold toTranspose
    refine ⟨_,thenDo 3 (exec_copy ((keep 7 (by decide)).trans rows) (by omega)) <|
      thenDo 2 (exec_copy (n := c) (by exact (keep 13 (by decide)).trans cols) (by omega)) <|
      thenDo 1 (exec_copy (n := z) (by exact (keep 12 (by decide)).trans count) (by omega))
        (exec_copy (n := p) (by exact endPtr) (by omega)),
      ⟨⟨(keep 1 (by decide)).trans head.one,rfl⟩,rfl,rfl,(keep 6 (by decide)).trans wt,
        rfl,endPtr⟩,rfl⟩
  obtain ⟨t,last,ptr',same⟩ := finish
  exact ⟨_,(start.seq (run.seq last)).within.mono (by omega),
    AtOps.seq start.within (WritesIn.read rfl) (AtOps.seq run.within writes (WritesIn.read rfl)),
    fun i => (congrFun same _).trans (out i),ptr',
    fun i hi => (congrFun same i).trans ((rest i hi).trans (congrFun mem i))⟩

def applyInPlace : Block :=
  .seq (scatter (term false)) <| .seq pivots (scatter (term true))

theorem inPlace_spec (l : List (Edit n)) (ptr : COO.Pointers s l.length r c v p p)
    (dim : s.regs 14 = .inl n) (mat : COO.Arrays s r c v (entries l))
    (diag : Holds s (v+l.length+1) d) (data : Holds s p x) (hr : r+l.length ≤ p)
    (hc : c+l.length ≤ p) (hv : v+l.length+1+n ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w applyInPlace s t (34*l.length+13*n+18) ∧
      Writes w applyInPlace s p n ∧ Holds t p (run (transposed l) (divide d (run l x))) ∧
      Outside s t p n := by
  obtain ⟨a,fw,w₁,y,k,f⟩ := forward l ptr mat data hr hc (by omega) room
  obtain ⟨b,div,w₂,u,ptr',g⟩ := pivots_spec (ptr.keep k) ((k 14 (by decide)).trans dim)
    (d := d) (fun i => (f _ (by omega)).trans (diag i)) y hr hc hv room
  have outside : Outside s b p n := fun i hi => (g i hi).trans (f i hi)
  obtain ⟨t,bw,w₃,out,_,h⟩ := backward l ptr' (mat.keep outside hr hc (by omega)) u hr hc
    (by omega) room
  exact ⟨t,(fw.within.seq (div.seq bw.within)).mono (by omega),
    AtOps.seq fw.within w₁ (AtOps.seq div w₂ w₃),out,fun i hi => (h i hi).trans (outside i hi)⟩

end
end MatrixAlgorithms.SparseFactor
