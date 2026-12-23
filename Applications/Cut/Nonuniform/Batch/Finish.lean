import Applications.Cut.Nonuniform.Batch.Loop
import Applications.Cut.Nonuniform.Score.Work

/-! Pass all computed rows to the original right-fold tie rule.
The output pointer refers to a length-prefixed rational indicator. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


def reset : Prog :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.copy 2 30)) <| .seq (.op (.copy 5 42)) <| .seq (.op (.copy 6 43)) <|
  .seq (.op (.alu .wordMul 7 ![30,30])) <| .seq (.op (.const 8 (.rational 0))) <|
  .seq (.op (.copy 21 46)) (.op (.copy 22 45))

theorem reset_spec (h : Ready s w a) (g : ArrayAt (view s) w (rows a) (flat (scores a))) :
    ∃ b, Exec w reset s b 9 ∧
      Scores.Trials (view b) w (cap a) (dem a) (rows a) a.C a.D (scores a) ∧
      (view b).regs 21 = .inl a.m := by
  have f := decode h.fit h.payload
  have room := h.fit.table
  unfold MeshRAM.table at room
  refine ⟨_,thenDo 8 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_copy (n := a.n) (by exact h.regs.dim) h.fit.dim) <|
    thenDo 5 (exec_copy (n := cap a) (by exact h.regs.cap)
      ((Nat.le_add_right ..).trans_lt f.C.fit)) <|
    thenDo 4 (exec_copy (n := dem a) (by exact h.regs.dem)
      ((Nat.le_add_right ..).trans_lt f.D.fit)) <|
    thenDo 3 (exec_wordMul (i := a.n) (j := a.n) (by exact h.regs.dim) (by exact h.regs.dim)
      h.fit.dim h.fit.dim (by omega)) <|
    thenDo 2 exec_zero <|
    thenDo 1 (exec_copy (n := a.m) (by exact h.regs.num) h.fit.small)
      (exec_copy (n := rows a) (by exact h.regs.out) ((Nat.le_add_right ..).trans_lt g.fit)),
    ⟨⟨rfl,rfl,rfl,rfl,rfl,f.C.keep rfl,f.D.keep rfl⟩,rfl,rfl,rfl,h.fit.small,g.keep rfl⟩,rfl⟩

def answer (a : Input) := List.ofFn (Scores.indicator (fromBits a.A a.C a.D (tape a)))

theorem result_eq (a : Input) :
    Scores.result a.C a.D (scores a) 0 = fromBits a.A a.C a.D (tape a) := by
  rw [Scores.result,List.drop_zero]
  rfl

def finish : Prog := .seq reset (lift Scores.selectOutput)
def finishCost (a : Input) := 9+(Scores.batchCost a.n a.m+Scores.outputCost a.n)

theorem finish_spec (h : Ready s w a) (g : ArrayAt (view s) w (rows a) (flat (scores a))) :
    ∃ b, ExecWithin w finish s b (finishCost a) ∧ slice 26 Rational.vector w (answer a) b := by
  obtain ⟨b,start,trial,num⟩ := reset_spec h g
  obtain ⟨d,run,ret⟩ := Scores.selectOutput_spec trial num h.fit.dim
  rw [result_eq] at ret
  obtain ⟨p,ptr,out⟩ := ret
  exact ⟨_,start.within.seq (Registers.within bank run),p,(Registers.read bank b d 26).trans ptr,out⟩

end SC.BatchRAM
