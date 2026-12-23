import Applications.Discrepancy.Gaussian.Determinant.Factor

/-! Swap the four base pointers after filling the smaller minor.
No matrix copy or third pair of buffers is needed. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def swap : Prog :=
  .seq (.op (.copy 3 4)) <| .seq (.op (.copy 4 6)) <| .seq (.op (.copy 6 3)) <|
  .seq (.op (.copy 3 5)) <| .seq (.op (.copy 5 7)) <| .seq (.op (.copy 7 3))
    (.op (.copy 2 21))

theorem swap_spec (sp : Space w lo hi p q r u (n+1)) (h : Stage s p q r u B c) :
    ∃ t, Exec w swap s t 7 ∧ Args t r u p q n ∧ Frame {2,3,4,5,6,7} ∅ s t := by
  have fp := sp.ordered
  have fq := sp.high.trans_lt sp.fit
  have fr := sp.outOrder
  have fu := sp.outHigh.trans_lt sp.fit
  have aux : ∃ t, Exec w swap s t 7 ∧ Args t r u p q n :=
    ⟨_,thenDo 6 (exec_copy h.args.re (by omega)) <|
      thenDo 5 (exec_copy (n := r) (by exact h.args.dstRe) (by omega)) <|
      thenDo 4 (exec_copy (n := p) rfl (by omega)) <|
      thenDo 3 (exec_copy (n := q) (by exact h.args.im) (by omega)) <|
      thenDo 2 (exec_copy (n := u) (by exact h.args.dstIm) (by omega)) <|
      thenDo 1 (exec_copy (n := q) rfl (by omega))
        (exec_copy (n := n) (by exact h.dim) sp.swap.dim),
      h.args.zero,h.args.one,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

def minor : Prog := .seq prepare (.seq reduce swap)

theorem minor_spec (sp : Space w lo hi p q r u (n+1)) (args : Args s p q r u (n+1))
    (mat : Stored s w p q B) (v : Selected s B c) (acc : Pair s 26 27 x) :
    ∃ t, ExecWithin w minor s t (3+(reduceCost n+7)) ∧
      Args t r u p q n ∧ Stored t w r u (next B c) ∧ Pair t 26 27 x ∧ Preserved s t lo hi := by
  obtain ⟨a,start,g,f⟩ := prepare_spec sp args v
  obtain ⟨b,fill,out,l⟩ := reduce_spec sp g (mat.keep f.mem_eq)
  obtain ⟨t,go,h,j⟩ := swap_spec sp (g.preserve l)
  have v := acc.keep f (by decide) (by decide)
  have vb : Pair b 26 27 x :=
    ⟨(l.reg 26 (by decide)).trans v.1,(l.reg 27 (by decide)).trans v.2⟩
  refine ⟨_,start.within.seq (fill.seq go.within),h,out.keep j.mem_eq,
    vb.keep j (by decide) (by decide),((f.union l).union j).mono ?_ ?_⟩
  · intro i hi
    simp [changeRegs,scratch] at hi ⊢
    omega
  · intro i ht
    have := sp.swap.low
    have := sp.swap.ordered
    have := sp.swap.high
    simp [target] at ht ⊢
    omega

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
