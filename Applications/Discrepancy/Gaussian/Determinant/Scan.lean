import Applications.Discrepancy.Gaussian.Determinant.Test

/-! Each scan step charges the read of both components, the test
and the conditional copies. Sign alternation also runs on a zero. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def examine : Prog :=
  .seq (.op (.alu .wordMul 14 ![3,2])) <| .seq (readPair 8 9 14) <|
  .seq (normSq 8 9) update

def advance : Prog :=
  .seq (.op (.alu .neg 29 ![29])) (.op (.alu .wordAdd 3 ![3,1]))

structure Searching (s : X) (w p q r u : ℕ) (B : Table (n+1)) (i : ℕ) : Prop where
  args : Args s p q r u (n+1)
  mat : Stored s w p q B
  idx : s.regs 3 = .inl i
  sign : s.regs 29 = .inr ((-1:ℚ)^i)
  zero : s.regs 30 = .inr 0
  prev : Candidate s B i

theorem examine_spec (h : Searching s w p q r u B c.val) (fit : n+1 < 2^w) :
    ∃ t, ExecWithin w examine s t 13 ∧ Candidate t B (c.val+1) ∧
      Frame {8,9,12,13,14,15,18,19,20,28} ∅ s t := by
  have lt : c.val*(n+1) < (n+1)*(n+1) := Nat.mul_lt_mul_of_pos_right c.isLt (Nat.succ_pos n)
  have room := h.mat.re.fit
  let a := s.set 14 (.inl (c.val*(n+1)))
  have step := exec_wordMul (dst := 14) (w := w) h.idx h.args.dim (c.isLt.trans fit) fit (by omega)
  have st : Stable s a := fun i hi => Function.update_of_ne (by omega : i ≠ 14) _ _
  obtain ⟨x,rd,val,f⟩ := read_spec (l := 8) (h := 9) (off := 14) (i := c) (j := 0)
    (h.args.keep st) (h.mat.keep rfl) rfl (by decide)
  obtain ⟨y,sq,mag,g⟩ := normSq_spec w val (by decide)
  have start := step.seq (rd.seq sq)
  have fr := Frame.scratch start.within {8,9,12,13,14,15} rfl
  obtain ⟨t,run,out⟩ := update_spec (c := c) (h.prev.keep fr (by decide))
    ((fr.reg 3 (by decide)).trans h.idx) ((fr.reg 29 (by decide)).trans h.sign)
    ((fr.reg 30 (by decide)).trans h.zero) (val.keep g (by decide) (by decide)) mag fit
  have e : ExecWithin w examine s t 13 :=
    step.within.seq (rd.within.seq (sq.within.seq run))
  exact ⟨_,e,out,Frame.scratch e _ (by decide)⟩

theorem advance_spec (h : Searching s w p q r u B i) (fit : n+1 < 2^w) (lt : i < n+1) :
    ∃ t, ExecWithin w (.seq examine advance) s t 15 ∧ Searching t w p q r u B (i+1) := by
  obtain ⟨x,body,cand,f⟩ := examine_spec (c := ⟨i,lt⟩) h fit
  have one := (f.reg 1 (by decide)).trans h.args.one
  have idx := (f.reg 3 (by decide)).trans h.idx
  have sign := (f.reg 29 (by decide)).trans h.sign
  let t := (x.set 29 (.inr (-((-1:ℚ)^i)))).set 3 (.inl (i+1))
  have go : Exec w advance x t 2 :=
    thenDo 1 (exec_neg sign) (exec_wordAdd (u := i) (v := 1)
      (by exact idx) (by exact one) (lt_of_le_of_lt lt fit))
  have run := body.seq go.within
  have fr := Frame.scratch run {3,8,9,12,13,14,15,18,19,20,28,29} rfl
  refine ⟨_,run,⟨?_,?_,?_,?_,?_,?_,?_⟩,h.mat.keep fr.mem_eq,rfl,?_,
    (fr.reg 30 (by decide)).trans h.zero,cand.keep (Frame.scratch go.within {3,29} (by decide))
      (by decide)⟩
  · exact (fr.reg 0 (by decide)).trans h.args.zero
  · exact (fr.reg 1 (by decide)).trans h.args.one
  · exact (fr.reg 2 (by decide)).trans h.args.dim
  · exact (fr.reg 4 (by decide)).trans h.args.re
  · exact (fr.reg 5 (by decide)).trans h.args.im
  · exact (fr.reg 6 (by decide)).trans h.args.dstRe
  · exact (fr.reg 7 (by decide)).trans h.args.dstIm
  · rw [pow_succ,mul_neg_one]; rfl

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
