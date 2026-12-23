import Applications.Discrepancy.Gaussian.Sampling.Rows

/-! Reserve space for the eventual interpolation input, followed by
the sample vectors and one reusable determinant workspace. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

abbrev gridEnd (n : ℕ) := MatrixAlgorithms.Elimination.lastCell (n+1)
def first (n : ℕ) := work n + gridEnd n
def realBase (n : ℕ) := first n+1
def secondHead (n : ℕ) := realBase n+(n+1)
def imagBase (n : ℕ) := secondHead n+1
def start (n : ℕ) := imagBase n+(n+1)
def srcIm (n : ℕ) := start n+n*n
def dstRe (n : ℕ) := srcIm n+n*n
def dstIm (n : ℕ) := dstRe n+n*n
def endPtr (n : ℕ) := dstIm n+n*n

structure Header (s : X) (n : ℕ) : Prop where
  dim : s.regs 32 = .inl n
  len : s.regs 33 = .inl (n+1)
  size : s.regs 34 = .inl (n*n)
  one : s.regs 35 = .inl 1
  re : s.regs 36 = .inl 2
  im : s.regs 37 = .inl (imag n)
  realPtr : s.regs 38 = .inl (realBase n)
  imagPtr : s.regs 39 = .inl (imagBase n)
  a : s.regs 40 = .inl (start n)
  b : s.regs 41 = .inl (srcIm n)
  c : s.regs 42 = .inl (dstRe n)
  d : s.regs 43 = .inl (dstIm n)
  ret : s.regs 46 = .inl (first n)
  grid : s.regs 47 = .inl (gridEnd n)

theorem Header.keep (g : Header s n) (f : High s t) : Header t n :=
  ⟨(f 32 (by decide)).trans g.dim,(f 33 (by decide)).trans g.len,
   (f 34 (by decide)).trans g.size,(f 35 (by decide)).trans g.one,
   (f 36 (by decide)).trans g.re,(f 37 (by decide)).trans g.im,
   (f 38 (by decide)).trans g.realPtr,(f 39 (by decide)).trans g.imagPtr,
   (f 40 (by decide)).trans g.a,(f 41 (by decide)).trans g.b,
   (f 42 (by decide)).trans g.c,(f 43 (by decide)).trans g.d,
   (f 46 (by decide)).trans g.ret,(f 47 (by decide)).trans g.grid⟩

theorem space (fit : endPtr n < 2^w) :
    Space w (start n) (endPtr n) (start n) (srcIm n) (dstRe n) (dstIm n) n := by
  unfold endPtr dstIm dstRe srcIm start imagBase secondHead realBase at *
  exact ⟨le_rfl,by omega,le_rfl,by omega,le_rfl,le_rfl,Or.inl le_rfl,fit,by omega⟩

def call : Prog :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.copy 1 35)) <| .seq (.op (.copy 2 32)) <|
  .seq (.op (.copy 4 40)) <| .seq (.op (.copy 5 41)) <| .seq (.op (.copy 6 42)) (.op (.copy 7 43))

theorem call_spec (g : Header s n) (fit : endPtr n < 2^w) :
    ∃ t, Exec w call s t 7 ∧ Args t (start n) (srcIm n) (dstRe n) (dstIm n) n ∧
      High s t ∧ t.mem = s.mem := by
  have sp := space fit
  have x := sp.high.trans_lt fit
  have y := sp.outHigh.trans_lt fit
  have z := sp.ordered
  have k := sp.outOrder
  have aux : ∃ t, Exec w call s t 7 ∧ Args t (start n) (srcIm n) (dstRe n) (dstIm n) n :=
    ⟨_,thenDo 6 (exec_word (Nat.two_pow_pos w)) <|
      thenDo 5 (exec_copy (n := 1) (by exact g.one) sp.one) <|
      thenDo 4 (exec_copy (n := n) (by exact g.dim) sp.dim) <|
      thenDo 3 (exec_copy (n := start n) (by exact g.a) (by omega)) <|
      thenDo 2 (exec_copy (n := srcIm n) (by exact g.b) (by omega)) <|
      thenDo 1 (exec_copy (n := dstRe n) (by exact g.c) (by omega))
        (exec_copy (n := dstIm n) (by exact g.d) (by omega)),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,run,out⟩ := aux
  have f := Frame.scratch run.within {i : Fin 48 | i < 32} (by decide)
  exact ⟨_,run,out,fun i hi => f.reg i (not_lt.mpr hi),f.mem_eq⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
