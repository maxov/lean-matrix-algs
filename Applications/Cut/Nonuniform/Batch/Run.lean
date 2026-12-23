import Applications.Cut.Nonuniform.Batch.Finish

/-! One initialized program for all rounding and selection. The
deterministic cost depends on the matrix and lengths alone. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


def program : Prog := .seq prepare (.seq loop finish)
def budget (a : Input) := prepCost a+(loopCost a+finishCost a)

def entry : Rep Q 48 Input := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (encoding.encode a) ∧ Fits w a

theorem realizes : Realizes program entry (slice 26 Rational.vector) answer budget
    (fun _ _ => True) := by
  rintro w a s ⟨zero,cells,fit⟩
  obtain ⟨b,setup,h⟩ := prepare_spec zero cells fit
  obtain ⟨c,trials,g,out⟩ := loop_spec h
  obtain ⟨d,select,ret⟩ := finish_spec g out
  exact ⟨_,setup.seq (trials.seq select),ret,trivial⟩

theorem pc : program.size < 2^11 := by decide

theorem execute (a : Input) (hw : 11 ≤ w) (fit : Fits w a) :
    ∃ t, ExecutesSlice w (program.program 26) (.initList (.inl 0) (encoding.encode a))
      (Rational.vector.encode (answer a)) t ∧ t ≤ budget a+1 :=
  realizes.executesSlice (a := a) (s := (State.initList (M := Q) (.inl 0) (encoding.encode a)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,fit⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

def charges (n k L M R P m : ℕ) := 96+7*L+12*n+
  n*(16*n^2+36*k*n+9*n+90*(2*k+1)^2+24)+n^2*(15*M+21)+R*(12*n^2+10)+
  m*(38+n*(14*M+39+R*(P+4))+18*n^3)

theorem time (a : Input) : budget a+1 =
    charges a.n (GramRAM.width a.toInput) (count a) (factor a.A).1 (scales a)
      (TrialRAM.peak (dist a)) a.m := by
  unfold budget prepCost factorCost initCost copyCost GramRAM.stageCost GramRAM.price
    measureCost Project.distCost enumCost Radii.cost Radii.rate Radii.searchCost
    loopCost cost projectCost Project.projCost finishCost Scores.batchCost Scores.rowCost
    Scores.outputCost charges
  rw [TrialRAM.time]
  unfold scales
  ring

end SC.BatchRAM
