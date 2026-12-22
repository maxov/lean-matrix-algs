import Algorithms.Matrix.Freivalds.Trial

/-! The loop condition tests the remaining trial count. A counterexample
sets the count and the acceptance flag to zero. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open scoped Matrix

variable {n p q u w : ℕ} {s t : D} {A B C : Dense.Mat n n} {l : List Bool}

def finish : Block :=
  .seq (.op (.alu .wordAdd 21 ![21,14])) <| .seq (.op (.const 8 (.rational 0))) <|
  .branch (.test .eq ![11,8]) (.op (.alu .wordSub 22 ![22,1]))
    (.seq (.op (.const 23 (.word 0))) (.op (.const 22 (.word 0))))

def loop : Block := .loop (belowLength 0 22) (.seq measure finish)

def fee (n : ℕ) := 27*(n*n)+51*n+53

variable {k : ℕ}

theorem finish_spec {z : ℝ} (h : Fixed s A B C u) (cur : s.regs 21 = .inl p)
    (count : s.regs 22 = .inl (k+1)) (flag : s.regs 23 = .inl 1)
    (acc : s.regs 11 = .inr z) (room : p+n < 2^w) (fit : k+1 < 2^w) :
    ∃ t, ExecWithin w finish s t 6 ∧ Fixed t A B C u ∧ t.mem = s.mem ∧
      t.regs 21 = .inl (p+n) ∧ t.regs 22 = .inl (if z = 0 then k else 0) ∧
      t.regs 23 = .inl (if z = 0 then 1 else 0) := by
  let d := (s.set 21 (.inl (p+n))).set 8 (.inr 0)
  have move := exec_wordAdd (dst := 21) cur h.rows room
  have test : (Cond.test (M := real) .eq ![11,8]).eval w d = some (decide (z = 0)) := by
    simp [Cond.eval, admissible, evalTest,Fin.forall_fin_two,d,Data.set,acc]
  have unchanged (i : Reg) (hi : Live i ∧ i.val ≤ 20) :
      i ≠ 8 ∧ i ≠ 21 ∧ i ≠ 22 ∧ i ≠ 23 := by
    revert i
    decide
  by_cases ok : z = 0
  · have dec := exec_wordSub (s := d) (dst := 22) (a := 22) (b := 1)
      (i := k+1) (j := 1) count h.one fit (by omega)
    rw [ite_eq_left ok,ite_eq_left ok]
    refine ⟨d.set 22 (.inl k),⟨4,by decide,move.seq (exec_zero.seq
      (.branch_pos (test.trans (by simp [ok])) dec))⟩,h.keep ?_ (fun _ _ => rfl),
      rfl,rfl,rfl,flag⟩
    intro i hi
    simp [Data.set,d,(unchanged i hi).1,(unchanged i hi).2.1,(unchanged i hi).2.2.1]
  · rw [ite_eq_right ok,ite_eq_right ok]
    refine ⟨(d.set 23 (.inl 0)).set 22 (.inl 0),⟨6,le_rfl,move.seq (exec_zero.seq
      (.branch_neg (test.trans (by simp [ok])) ((exec_word (Nat.two_pow_pos w)).seq
        (exec_word (Nat.two_pow_pos w)))))⟩,h.keep ?_ (fun _ _ => rfl),rfl,rfl,rfl,rfl⟩
    intro i hi
    simp [Data.set,d,(unchanged i hi).1,(unchanged i hi).2.1,
      (unchanged i hi).2.2.1,(unchanged i hi).2.2.2]

theorem loop_spec (h : Fixed s A B C u) (cur : s.regs 21 = .inl p)
    (count : s.regs 22 = .inl k) (flag : s.regs 23 = .inl 1)
    (tape : Bits s p l) (len : k*n ≤ l.length) (sep : p+l.length ≤ u)
    (room : u+n+n+n < 2^w) (fit : k < 2^w) :
    ∃ t, ExecWithin w loop s t (rounds A B C k l * fee n + 2) ∧
      Fixed t A B C u ∧ Outside s t u (3*n) ∧
      t.regs 21 = .inl (p+rounds A B C k l * n) ∧
      t.regs 23 = .inl (accepts A B C k l).toNat := by
  induction k generalizing l s p with
  | zero =>
    rw [show rounds A B C 0 l = 0 from rfl,zero_mul,zero_mul,zero_add,Nat.add_zero]
    exact ⟨s,⟨2,le_rfl,.loop_exit ((belowLength_eval fit le_rfl h.zero count).trans (by simp))⟩,
      h,fun _ _ => rfl,cur,flag⟩
  | succ k ih =>
    rw [Nat.succ_mul] at len
    have guard := (belowLength_eval fit (Nat.zero_le _) h.zero count).trans
      (show some (decide (0 < k+1)) = some true by simp)
    obtain ⟨d,z,run,acc,eq,save,rest⟩ := measure_spec h cur tape (by omega) sep room
    have hd := h.keep (t := d) (fun i hi => save i hi.1) (fun j hj => rest _ (.inl hj))
    obtain ⟨e,done,he,mem,pos,left,status⟩ := finish_spec hd ((save 21 (by decide)).trans cur)
      ((save 22 (by decide)).trans count) ((save 23 (by decide)).trans flag)
      acc (by omega) fit
    have outside : Outside s e u (3*n) := fun j hj => (congrFun mem j).trans (rest j hj)
    have attempt : (test A B C).attempt (l.take (test A B C).width) =
        if z = 0 then none else some () := by
      simp only [test,Cslib.Algorithms.Lean.Freivalds.check,vector,Cslib.BitString.ofList_take,
        decide_eq_true_eq,eq]
    rw [rounds,Tape.blocks,accepts,Cslib.Probability.BlockRejectionSpec.decodeTrials_succ,attempt]
    by_cases good : z = 0
    · rw [ite_eq_left good] at left status
      have move : Bits e (p+n) (l.drop n) := by
        intro i hi
        rw [List.getElem_drop,Nat.add_assoc]
        exact (outside _ (.inl (by rw [List.length_drop] at hi; omega))).trans (tape _ _)
      obtain ⟨t,tail,endh,f,ptr,accept⟩ := ih he pos left status move
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (by omega)
      simp only [good,ite_true]
      change ∃ t, ExecWithin w loop s t ((rounds A B C k (l.drop n)+1)*fee n+2) ∧
        Fixed t A B C u ∧ Outside s t u (3*n) ∧
        t.regs 21 = .inl (p+(rounds A B C k (l.drop n)+1)*n) ∧
        t.regs 23 = .inl (accepts A B C k (l.drop n)).toNat
      rw [Nat.succ_mul (rounds _ _ _ _ _),Nat.succ_mul (rounds _ _ _ _ _)]
      refine ⟨t,(Cslib.Program.ExecWithin.loop_iter guard (run.seq done) tail).mono ?_,endh,
        fun j hj => (f j hj).trans (outside j hj),ptr.trans (by congr 1; omega),accept⟩
      unfold fee; omega
    · rw [ite_eq_right good] at left status
      have stop : ExecWithin w loop e e 2 :=
        ⟨2,le_rfl,.loop_exit ((belowLength_eval (Nat.two_pow_pos w) le_rfl he.zero left).trans (by simp))⟩
      simp only [good,ite_false,one_mul]
      refine ⟨e,(Cslib.Program.ExecWithin.loop_iter guard (run.seq done) stop).mono ?_,he,
        outside,pos,status⟩
      unfold fee; omega

end
end MatrixAlgorithms.Freivalds
