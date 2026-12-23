import Applications.Discrepancy.Gaussian.Sampling.Start

/-! Set the two output addresses, four square buffers and the
sample cursor. The high registers survive every determinant call. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def install : Prog :=
  .seq (.op (.alu .wordAdd 38 ![46,35])) <| .seq (.op (.alu .wordAdd 39 ![38,33])) <|
  .seq (.op (.alu .wordAdd 39 ![39,35])) <| .seq (.op (.alu .wordAdd 40 ![39,33])) <|
  .seq (.op (.alu .wordAdd 41 ![40,34])) <| .seq (.op (.alu .wordAdd 42 ![41,34])) <|
  .seq (.op (.alu .wordAdd 43 ![42,34])) (.op (.const 44 (.word 0)))

theorem install_spec (g : Setup s n) (fit : endPtr n < 2^w) :
    ∃ t, Exec w install s t 8 ∧ Header t n ∧ t.regs 44 = .inl 0 ∧ t.mem = s.mem := by
  have a : dstIm n < 2^w := by unfold endPtr at fit; omega
  have b : dstRe n < 2^w := by unfold dstIm at a; omega
  have c : srcIm n < 2^w := by unfold dstRe at b; omega
  have d : start n < 2^w := by unfold srcIm at c; omega
  have e : imagBase n < 2^w := by unfold start at d; omega
  have f : secondHead n < 2^w := by unfold imagBase at e; omega
  have j : realBase n < 2^w := by unfold secondHead at f; omega
  exact ⟨_,thenDo 7 (exec_wordAdd g.ret g.one j) <|
    thenDo 6 (exec_wordAdd (u := realBase n) (v := n+1) rfl (by exact g.len) f) <|
    thenDo 5 (exec_wordAdd (u := secondHead n) (v := 1) rfl (by exact g.one) e) <|
    thenDo 4 (exec_wordAdd (u := imagBase n) (v := n+1) rfl (by exact g.len) d) <|
    thenDo 3 (exec_wordAdd (u := start n) (v := n*n) rfl (by exact g.size) c) <|
    thenDo 2 (exec_wordAdd (u := srcIm n) (v := n*n) rfl (by exact g.size) b) <|
    thenDo 1 (exec_wordAdd (u := dstRe n) (v := n*n) rfl (by exact g.size) a)
      (exec_word (Nat.two_pow_pos w)),
    ⟨g.dim,g.len,g.size,g.one,g.re,g.im,rfl,rfl,rfl,rfl,rfl,rfl,g.ret,g.grid⟩,rfl,rfl⟩

def generate : Prog := .seq init (.seq install loop)

theorem generate_spec (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩)) (fit : endPtr n < 2^w) :
    ∃ t, ExecWithin w generate s t (12+(8+cost n)) ∧ Prefix w A (n+1) t := by
  have room : first n+(n+1) < 2^w := by
    unfold endPtr dstIm dstRe srcIm start imagBase secondHead realBase at fit
    omega
  obtain ⟨a,read,g,mat⟩ := init_spec (A := A) zero cells room
  obtain ⟨b,go,h,idx,mem⟩ := install_spec g fit
  obtain ⟨t,run,out⟩ := loop_spec h idx (mat.keep mem) fit
  exact ⟨_,read.within.seq (go.within.seq run),out⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
