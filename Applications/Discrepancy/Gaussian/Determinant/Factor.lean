import Applications.Discrepancy.Gaussian.Determinant.Reduce

/-! Accumulate the signed pivot before reusing the source buffers.
The row offset and new array length are computed just once per stage. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def factor : Prog :=
  .seq (.op (.copy 8 26)) <| .seq (.op (.copy 9 27)) <|
  .seq (.op (.alu .mul 10 ![28,18])) <| .seq (.op (.alu .mul 11 ![28,19])) <|
  .seq multiply <| .seq (.op (.copy 26 8)) (.op (.copy 27 9))

theorem factor_spec (w : ℕ) (acc : Pair s 26 27 x) (h : Selected s B c) :
    ∃ t, Exec w factor s t 12 ∧ Pair t 26 27 (mul x (signed c.val (B c 0))) ∧
      Frame {i : Fin 48 | i ∈ temps ∨ i = 26 ∨ i = 27} ∅ s t := by
  obtain ⟨_,_,v,sign⟩ := h
  let y := signed c.val (B c 0)
  let a := (((s.set 8 (.inr x.1)).set 9 (.inr x.2)).set 10 (.inr y.1)).set 11 (.inr y.2)
  obtain ⟨u,prod,out,_⟩ := multiply_spec (s := a) (x := x) (y := y) w ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  let t := (u.set 26 (.inr (mul x y).1)).set 27 (.inr (mul x y).2)
  have e : Exec w factor s t 12 :=
    thenDo 11 (move acc.1) <| thenDo 10 (move (f := x.2) (by exact acc.2)) <|
    thenDo 9 (exec_mul (x := (-1:ℚ)^c.val) (y := (B c 0).1) (by exact sign) (by exact v.1)) <|
    thenDo 8 (exec_mul (x := (-1:ℚ)^c.val) (y := (B c 0).2) (by exact sign) (by exact v.2)) <|
    thenDo 2 prod <| thenDo 1 (move out.1) (move (f := (mul x y).2) (by exact out.2))
  exact ⟨_,e,⟨rfl,rfl⟩,Frame.scratch e.within _ (by decide)⟩

def prepare : Prog :=
  .seq (.op (.alu .wordSub 21 ![2,1])) <| .seq (.op (.alu .wordMul 22 ![21,21]))
    (.op (.alu .wordMul 25 ![20,2]))

theorem prepare_spec (sp : Space w lo hi p q r u (n+1)) (args : Args s p q r u (n+1))
    (h : Selected s B c) :
    ∃ t, Exec w prepare s t 3 ∧ Stage t p q r u B c ∧ Frame {21,22,25} ∅ s t := by
  have lt : c.val*(n+1) < (n+1)*(n+1) := Nat.mul_lt_mul_of_pos_right c.isLt (by omega)
  have small := sp.swap.dim
  have sub := exec_wordSub (dst := 21) args.dim args.one sp.dim (Nat.le_add_left ..)
  rw [Nat.add_sub_cancel] at sub
  have aux : ∃ t, Exec w prepare s t 3 ∧ Stage t p q r u B c :=
    ⟨_,thenDo 2 sub <|
      thenDo 1 (exec_wordMul (i := n) (j := n) rfl rfl small small sp.swap.square)
        (exec_wordMul (i := c.val) (j := n+1) (by exact h.2.1) (by exact args.dim)
          (c.isLt.trans sp.dim) sp.dim (lt.trans sp.square)),
      ⟨args.zero,args.one,args.dim,args.re,args.im,args.dstRe,args.dstIm⟩,h.1,
      ⟨h.2.2.1.1,h.2.2.1.2⟩,h.2.1,rfl,rfl,rfl⟩
  obtain ⟨t,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
