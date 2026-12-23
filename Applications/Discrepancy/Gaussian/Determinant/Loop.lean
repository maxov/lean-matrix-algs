import Applications.Discrepancy.Gaussian.Determinant.Step

/-! Cubic elimination with an accumulated determinant. The cost
includes the missing-pivot path, loop control and the empty determinant. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def loopCost (n : ℕ) := 16*n^3+35*n+2

theorem stageBound (n : ℕ) :
    findCost (n+1)+(stepCost n+1)+loopCost n+2 ≤ loopCost (n+1) := by
  unfold findCost stepCost reduceCost loopCost
  ring_nf
  omega

theorem loop_spec (sp : Space w lo hi p q r u n) (args : Args s p q r u n)
    (mat : Stored s w p q A) (acc : Pair s 26 27 x) :
    ∃ t y, ExecWithin w loop s t (loopCost n) ∧ Pair t 26 27 y ∧
      embed y = embed x * (A.map embed).det ∧ Preserved s t lo hi := by
  induction n generalizing s p q r u x with
  | zero =>
    have exit : Exec w loop s s 2 :=
      .loop_exit ((belowLength_eval sp.dim le_rfl args.zero args.dim).trans (by simp))
    exact ⟨_,_,exit.within,acc,by simp [det_fin_zero],Frame.refl _⟩
  | succ n ih =>
    have go := (belowLength_eval sp.dim (Nat.zero_le _) args.zero args.dim).trans
      (show some (decide (0 < n+1)) = some true by simp)
    obtain ⟨a,scan,g,f⟩ := find_spec args mat sp.dim
    have pre : Preserved s a lo hi :=
      f.mono (by intro i hi; simp at hi ⊢; omega) (Set.empty_subset _)
    rcases g.prev with ⟨idx,no⟩|⟨c,v⟩
    · obtain ⟨t,branch,exit,out,fr⟩ := stopped_run (lo := lo) (hi := hi) sp.dim g.args idx
      have run : ExecWithin w loop s t (findCost (n+1)+5+2+2) :=
        .loop_iter (T₁ := findCost (n+1)+5) (T₂ := 2) go (scan.seq branch) exit.within
      refine ⟨_,_,run.mono ?_,out,?_,Frame.trans pre fr⟩
      · have h := stageBound n
        unfold stepCost loopCost at *
        omega
      · rw [missing no,mul_zero]; exact (embed_zero _).mpr rfl
    · obtain ⟨b,branch,h,m,z,fb⟩ := step_run sp g.args g.mat
        (acc.keep f (by decide) (by decide)) v
      obtain ⟨t,y,rest,out,eq,ft⟩ := ih sp.swap h m z
      have run : ExecWithin w loop s t (findCost (n+1)+(stepCost n+1)+loopCost n+2) :=
        .loop_iter go (scan.seq branch) rest
      exact ⟨_,_,run.mono (stageBound n),out,by rw [eq,embed_mul,mul_assoc,pivot_identity v.1],
        Frame.trans (Frame.trans pre fb) ft⟩

def det : Prog := .seq (.op (.const 26 (.rational 1))) <| .seq (.op (.const 27 (.rational 0))) loop

theorem det_spec (sp : Space w lo hi p q r u n) (args : Args s p q r u n)
    (mat : Stored s w p q A) :
    ∃ t, ExecWithin w det s t (1+(1+loopCost n)) ∧ Pair t 26 27 (evaluate A) ∧
      Preserved s t lo hi := by
  let a := (s.set 26 (.inr 1)).set 27 (.inr 0)
  have g : Args a p q r u n :=
    ⟨args.zero,args.one,args.dim,args.re,args.im,args.dstRe,args.dstIm⟩
  obtain ⟨t,y,run,out,eq,f⟩ := loop_spec (x := (1,0)) sp g (mat.keep rfl) ⟨rfl,rfl⟩
  have same : y = evaluate A := by
    have one : embed (1,0) = 1 := by simp [embed,Complex.ext_iff]
    rw [one,one_mul,← evaluate_correct] at eq
    apply sub_eq_zero.mp
    apply (embed_zero _).mp
    rw [embed_sub,eq,sub_self]
  rw [same] at out
  refine ⟨_,exec_one.within.seq (exec_zero.within.seq run),out,Frame.trans ?_ f⟩
  refine ⟨fun i hi => ?_,fun _ _ => rfl⟩
  simp at hi
  simp [a,Data.set,show i ≠ 26 by omega,show i ≠ 27 by omega]

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
