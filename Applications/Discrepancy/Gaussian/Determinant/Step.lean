import Applications.Discrepancy.Gaussian.Determinant.Swap

/-! One successful stage and the singular exit. Both preserve
the surrounding memory and the caller's upper registers. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def step : Prog := .seq factor minor
def stepCost (n : ℕ) := 12+(3+(reduceCost n+7))
def stopped : Prog :=
  .seq (.op (.const 26 (.rational 0))) <| .seq (.op (.const 27 (.rational 0)))
    (.op (.const 2 (.word 0)))

def branch : Prog := .branch (belowLength 20 2) step stopped
def body : Prog := .seq find branch
def loop : Prog := .loop (belowLength 0 2) body

theorem step_run (sp : Space w lo hi p q r u (n+1)) (args : Args s p q r u (n+1))
    (mat : Stored s w p q B) (acc : Pair s 26 27 x) (v : Selected s B c) :
    ∃ t, ExecWithin w branch s t (stepCost n+1) ∧ Args t r u p q n ∧
      Stored t w r u (next B c) ∧ Pair t 26 27 (mul x (signed c.val (B c 0))) ∧ Preserved s t lo hi := by
  obtain ⟨a,run,out,f⟩ := factor_spec w acc v
  have ga : Args a p q r u (n+1) :=
    ⟨(f.reg 0 (by decide)).trans args.zero,(f.reg 1 (by decide)).trans args.one,
     (f.reg 2 (by decide)).trans args.dim,(f.reg 4 (by decide)).trans args.re,
     (f.reg 5 (by decide)).trans args.im,(f.reg 6 (by decide)).trans args.dstRe,
     (f.reg 7 (by decide)).trans args.dstIm⟩
  have va : Selected a B c :=
    ⟨v.1,(f.reg 20 (by decide)).trans v.2.1,v.2.2.1.keep f (by decide) (by decide),
      (f.reg 28 (by decide)).trans v.2.2.2⟩
  obtain ⟨t,go,g,m,z,l⟩ := minor_spec sp ga (mat.keep f.mem_eq) va out
  have test := (belowLength_eval sp.dim c.isLt.le v.2.1 args.dim).trans
    (show some (decide (c.val < n+1)) = some true by rw [decide_eq_true c.isLt])
  refine ⟨_,.branch_pos test (run.within.seq go),g,m,z,Frame.trans (f.mono ?_ (Set.empty_subset _)) l⟩
  intro j hj
  simp [temps] at hj ⊢
  omega

theorem stopped_run (fit : n+1 < 2^w) (args : Args s p q r u (n+1))
    (idx : s.regs 20 = .inl (n+1)) :
    ∃ t, ExecWithin w branch s t 5 ∧ Exec w loop t t 2 ∧ Pair t 26 27 (0,0) ∧ Preserved s t lo hi := by
  let t := ((s.set 26 (.inr 0)).set 27 (.inr 0)).set 2 (.inl 0)
  have run : Exec w stopped s t 3 :=
    thenDo 2 exec_zero (thenDo 1 exec_zero (exec_word (Nat.two_pow_pos w)))
  have exit : Exec w loop t t 2 :=
    .loop_exit ((belowLength_eval (s := t) (Nat.two_pow_pos w) le_rfl
      (idx := 0) (len := 2) (by exact args.zero) rfl).trans (by simp))
  exact ⟨_,.branch_neg ((belowLength_eval fit le_rfl idx args.dim).trans (by simp)) run.within,
    exit,⟨rfl,rfl⟩,(Frame.scratch run.within {i : Fin 48 | i < 32} (by decide)).mono
      Set.Subset.rfl (Set.empty_subset _)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
