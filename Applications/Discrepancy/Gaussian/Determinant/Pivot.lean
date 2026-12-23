import Applications.Discrepancy.Gaussian.Determinant.Scan

/-! A sentinel equal to the dimension denotes an all-zero first
column. This branch returns zero without executing a division. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def find : Prog :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.copy 20 2)) <|
  .seq (.op (.const 29 (.rational 1))) <| .seq (.op (.const 30 (.rational 0)))
    (.loop (belowLength 3 2) (.seq examine advance))

def findCost (m : ℕ) := 4+(m*(15+2)+2)

theorem find_spec (args : Args s p q r u (n+1)) (mat : Stored s w p q B) (fit : n+1 < 2^w) :
    ∃ t, ExecWithin w find s t (findCost (n+1)) ∧ Searching t w p q r u B (n+1) ∧
      Frame {3,8,9,12,13,14,15,18,19,20,28,29,30} ∅ s t := by
  let a := (((s.set 3 (.inl 0)).set 20 (.inl (n+1))).set 29 (.inr 1)).set 30 (.inr 0)
  have start : Searching a w p q r u B 0 :=
    ⟨⟨args.zero,args.one,args.dim,args.re,args.im,args.dstRe,args.dstIm⟩,
      mat.keep rfl,rfl,by rw [pow_zero]; rfl,rfl,Or.inl ⟨rfl,fun _ h => False.elim (by omega)⟩⟩
  obtain ⟨t,run,out⟩ := scan 3 2 fit (fun i t => Searching t w p q r u B i)
    (fun _ _ g => ⟨g.idx,g.args.dim⟩) start (fun _ _ g hi => advance_spec g fit hi)
  have e : ExecWithin w find s t (findCost (n+1)) := by
    rw [findCost,show 4 = 1+(1+(1+1)) by decide]
    simp only [Nat.add_assoc]
    exact (exec_word (Nat.two_pow_pos w)).within.seq <|
      (exec_copy (n := n+1) (by exact args.dim) fit).within.seq <|
      exec_one.within.seq (exec_zero.within.seq run)
  exact ⟨_,e,out,Frame.scratch e _ (by decide)⟩

theorem missing (h : ∀ i : Fin (n+1), i.val < n+1 → B i 0 = (0,0)) :
    (B.map embed).det = 0 := by
  have all (i : Fin (n+1)) : embed (B i 0) = 0 := (embed_zero _).mpr (h i i.isLt)
  simp [Matrix.det_succ_column_zero, all]

theorem pivot_identity (h : B c 0 ≠ (0,0)) :
    (B.map embed).det = embed (signed c.val (B c 0)) * ((next B c).map embed).det := by
  rw [embed_signed,next_eq]
  exact pivot_det (B.map embed) c (fun he => h ((embed_zero _).mp he))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
