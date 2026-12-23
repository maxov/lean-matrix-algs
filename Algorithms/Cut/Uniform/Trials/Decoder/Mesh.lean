import Algorithms.Cut.Uniform.Trials.Decoder.Grids
import Algorithms.Machine.Algebraic.Natural

/-! Compute the common mesh from the two list lengths and the
dyadic tolerance. This is a constant-size arithmetic expression. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Formula Expr
variable {n m r w : ℕ}

def spread := num 2 * input 1 * (input 0 * input 0 * input 0 * input 0 * input 0 * input 0)
def maxC := num 12 * input 0 * spread * input 0
def denominator := num 4 * (num 4 * input 1 * (maxC*maxC)) * (spread * input 1)
def spacing :=
  let tol := num 1 / input 2
  let cap := num 1 / denominator
  ifLT tol cap tol cap / (input 0 + num 1)
def args (n m r : ℕ) : Fin 6 → ℝ := ![n,m,↑(2^(7*r+3):ℕ),0,0,0]

theorem denominator_eval : denominator.eval 0 (args n m r) = Conditioning.probeDen n m := by
  norm_num [denominator,maxC,spread,args,Conditioning.probeDen,Conditioning.wMax,
    Conditioning.aMax,Conditioning.cMax,Conditioning.cDen,Conditioning.spread]
  ring

theorem spacing_eval : spacing.eval 0 (args n m r) = step n m r := by
  simp [spacing,denominator_eval,step,mesh,Tape.accuracy,Sides.count,RealCut.count_list,
    Work.tolerance,one_div]
  simp [args,min_def]
  split_ifs <;> first | rfl | grind

def load (n m r : ℕ) : Cslib.GenericRAM.Code real 32 :=
  .seq (.op (.const 1 (.word 0))) <|
  .seq (natural 26 n) <| .seq (natural 27 m) <| .seq (natural 28 (2^(7*r+3))) <|
  .seq (.op (.const 29 (.rational 0))) <| .seq (.op (.const 30 (.rational 0)))
    (.op (.const 31 (.rational 0)))

def compute (n m r : ℕ) : Cslib.GenericRAM.Code real 32 :=
  .seq (.seq (load n m r) spacing.code) (.op (.copy 29 0))

theorem compute_spec (s : Data real 32) (fn : n < 2^w) (fm : m < 2^w)
    (fr : 2^(7*r+3) < 2^w) :
    ∃ t, Exec w (compute n m r) s t (10+spacing.cost 0+1) ∧
      t.regs 29 = .inr (step n m r) ∧ t.mem = s.mem := by
  have init : ∃ t, Exec w (load n m r) s t 10 ∧ Inputs 0 (args n m r) t ∧ t.mem = s.mem := by
    refine ⟨_,thenDo 9 (exec_word (Nat.two_pow_pos w)) <|
      thenDo 7 (exec_natural fn) <| thenDo 5 (exec_natural fm) <|
      thenDo 3 (exec_natural fr) <| thenDo 2 exec_zero <| thenDo 1 exec_zero exec_zero,
      ⟨rfl,?_⟩,rfl⟩
    intro i
    fin_cases i <;> rfl
  obtain ⟨t,h,p,b⟩ := init
  obtain ⟨u,ex,a,c⟩ := spacing.spec p (lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) fr)
    (Nat.two_pow_pos w) (by decide)
  rw [spacing_eval] at a
  exact ⟨_,(h.seq ex).seq (exec_realCopy a),rfl,c.mem_eq.trans b⟩

end UniformCut.Grid.Coordinates.Decoder
