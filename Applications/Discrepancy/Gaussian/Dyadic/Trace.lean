import Applications.Discrepancy.Gaussian.Taylor.Call
import Algorithms.Numerics.Denominator.Work

/-! Read the trace from the penultimate coefficient. In dimension
zero there is no such coefficient and the trace is zero. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

theorem trace_eq (A : Table n) (hn : 0 < n) :
    -(coeffRun A)[n-1].1 = realTrace A := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let i : Fin (n+1) := ⟨n-1,by omega⟩
  have eq : embed (coeffRun A)[n-1] = (A.map embed).charpoly.coeff (n-1) :=
    coeffRun_correct A i
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_neg,← realTrace_eq,Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin,← eq]
  rfl

def readTrace : Prog :=
  .seq (.op (.alu .wordSub 8 ![33,35])) <| .seq (.op (.alu .toField 10 ![8])) <|
  .branch (belowLength 35 33)
    (.seq (.op (.alu .wordSub 8 ![8,35])) <| .seq (loadAt 9 11 36 8) (.op (.alu .neg 9 ![9])))
    (.op (.const 9 (.rational 0)))

theorem readTrace_spec (h : Cache s w p q A) :
    ∃ t, ExecWithin w readTrace s t 7 ∧ t.regs 9 = .inr (realTrace A) ∧
      t.regs 10 = .inr (n:ℚ) ∧ Frame {8,9,10,11} ∅ s t := by
  have sub := exec_wordSub (dst := 8) h.len h.one h.fit (Nat.le_add_left ..)
  rw [Nat.add_sub_cancel] at sub
  let a := (s.set 8 (.inl n)).set 10 (.inr n)
  have test := belowLength_eval (s := a) (idx := 35) (len := 33) h.fit
    (Nat.le_add_left 1 n) h.one h.len
  have small := (Nat.lt_succ_self n).trans h.fit
  have aux : ∃ t, ExecWithin w readTrace s t 7 ∧ t.regs 9 = .inr (realTrace A) ∧
      t.regs 10 = .inr (n:ℚ) := by
    cases n with
    | zero =>
      have run : Exec w readTrace s (a.set 9 (.inr 0)) 5 :=
        thenDo 4 sub <| thenDo 3 (exec_toField (i := 0) rfl small)
          (.branch_neg (n := 1) (test.trans (by simp)) exec_zero)
      exact ⟨_,run.within.mono (by decide),by simp [Data.set,realTrace],rfl⟩
    | succ n =>
      have drop := exec_wordSub (s := a) (dst := 8) (a := 8) (b := 35) (i := n+1)
        (j := 1) rfl h.one small (Nat.le_add_left ..)
      rw [Nat.add_sub_cancel] at drop
      have cell := h.realData.cell ⟨n,by omega⟩
      have room := h.realData.fit
      let t := (((a.set 8 (.inl n)).set 11 (.inl (p+n))).set 9
        (.inr (coeffRun A)[n].1)).set 9 (.inr (-(coeffRun A)[n].1))
      have run : Exec w readTrace s t 7 :=
        thenDo 6 sub <| thenDo 5 (exec_toField (i := n+1) rfl small) <|
          .branch_pos (n := 4) (test.trans (by simp)) <| thenDo 3 drop <|
            thenDo 1 (exec_loadFieldAt (a := p) (i := n) (by exact h.re) rfl (by omega) cell)
              (exec_neg (x := (coeffRun A)[n].1) rfl)
      exact ⟨_,run.within,by rw [← trace_eq A (by omega)]; rfl,rfl⟩
  obtain ⟨_,run,v,d⟩ := aux
  exact ⟨_,run,v,d,Frame.scratch run _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
