import Applications.Discrepancy.Gaussian.Determinant.Pivot

/-! Map a flat index of the smaller table to the surviving row and
column of the old one. This is exactly Fin.succAbove at the pivot. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

structure Stage (s : X) (p q r u : ℕ) (B : Table (n+1)) (c : Fin (n+1)) : Prop where
  args : Args s p q r u (n+1)
  ne : B c 0 ≠ (0,0)
  pivot : Pair s 18 19 (B c 0)
  idx : s.regs 20 = .inl c.val
  dim : s.regs 21 = .inl n
  count : s.regs 22 = .inl (n*n)
  row : s.regs 25 = .inl (c.val*(n+1))

def bypass : Prog := .branch (belowLength 23 20) .skip (.op (.alu .wordAdd 23 ![23,1]))

theorem bypass_spec {j : Fin n} (h : Stage s p q r u B c) (fit : n+1 < 2^w)
    (v : s.regs 23 = .inl j.val) :
    ∃ t, ExecWithin w bypass s t 3 ∧ t.regs 23 = .inl (c.succAbove j).val ∧ Frame {23} ∅ s t := by
  have test := wordLt_eval (j.isLt.trans (by omega : n < 2^w)) (c.isLt.trans fit) v h.idx
  by_cases lt : j.val < c.val
  · rw [Fin.succAbove_of_castSucc_lt c j lt]
    have e : Exec w bypass s s 1 := .branch_pos (n := 0) (test.trans (by simp [lt])) .skip
    exact ⟨_,e.within.mono (by decide),v,.refl _⟩
  · rw [Fin.succAbove_of_le_castSucc c j (le_of_not_gt lt)]
    have e : Exec w bypass s (s.set 23 (.inl (j.val+1))) 3 :=
      .branch_neg (n := 1) (test.trans (by simp [lt])) (exec_wordAdd v h.args.one (by omega))
    exact ⟨_,e.within,rfl,.set ..⟩

def splitIndex : Prog :=
  .seq (.op (.alu .wordDiv 23 ![3,21])) <| .seq (.op (.alu .wordMod 24 ![3,21]))
    (.op (.alu .wordAdd 24 ![24,1]))

def indices : Prog := .seq splitIndex (.seq bypass (.op (.alu .wordMul 23 ![23,2])))

theorem indices_spec (z : Fin (n*n)) (h : Stage s p q r u B c)
    (fit : n+1 < 2^w) (big : (n+1)*(n+1) < 2^w) (room : n*n < 2^w) (idx : s.regs 3 = .inl z.val) :
    ∃ t, ExecWithin w indices s t 7 ∧ t.regs 23 = .inl ((c.succAbove z.divNat).val*(n+1)) ∧
      t.regs 24 = .inl z.modNat.succ.val ∧ Frame {23,24} ∅ s t := by
  have small : n < 2^w := by omega
  have pos := Nat.zero_lt_of_lt z.modNat.isLt
  let a := ((s.set 23 (.inl z.divNat.val)).set 24 (.inl z.modNat.val)).set 24 (.inl z.modNat.succ.val)
  have g : Stage a p q r u B c :=
    ⟨⟨h.args.zero,h.args.one,h.args.dim,h.args.re,h.args.im,h.args.dstRe,h.args.dstIm⟩,
      h.ne,⟨h.pivot.1,h.pivot.2⟩,h.idx,h.dim,h.count,h.row⟩
  obtain ⟨x,run,j,fr⟩ := bypass_spec (j := z.divNat) g fit rfl
  let i := c.succAbove z.divNat
  have lt : i.val*(n+1) < (n+1)*(n+1) := Nat.mul_lt_mul_of_pos_right i.isLt (by omega)
  have mul := exec_wordMul (dst := 23) (w := w) j ((fr.reg 2 (by decide)).trans g.args.dim)
    (i.isLt.trans fit) fit (lt.trans big)
  have init : Exec w splitIndex s a 3 :=
    thenDo 2 (exec_wordDiv idx h.dim (z.isLt.trans room) small pos) <|
      thenDo 1 (exec_wordMod (i := z.val) (j := n) (by exact idx) (by exact h.dim)
        (z.isLt.trans room) small pos)
        (exec_wordAdd (u := z.modNat.val) (v := 1) rfl (by exact h.args.one) (lt_of_le_of_lt z.modNat.isLt small))
  have e : ExecWithin w indices s (x.set 23 (.inl (i.val*(n+1)))) 7 :=
    init.within.seq (run.seq mul.within)
  exact ⟨_,e,rfl,(fr.reg 24 (by decide)).trans rfl,Frame.scratch e _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
