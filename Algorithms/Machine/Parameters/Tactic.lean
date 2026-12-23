module
public import Algorithms.Machine.Parameters.Counter
public import Algorithms.Machine.Parameters.Field

/-! Structural proof rules for parameterized code. Unfold the
domain-specific constructors before invoking these tactics. Fixed
subroutines are kept intact, including large compiled calls. -/
public section
namespace RAMLib.Parameters

macro "parameter_code" : tactic => `(tactic|
  with_reducible
    repeat' first
      | assumption
      | apply Template.fixed
      | apply Uniform.fixed
      | apply Template.rename
      | apply Template.seq
      | apply Template.word
      | apply Template.rational
      | apply Template.loop
      | apply Template.loopUntil
      | apply Template.branch
      | apply Uniform.seq
      | apply Uniform.cpu
      | apply Uniform.branch
      | apply Uniform.loop)

macro "parameter_arith" : tactic => `(tactic|
  with_reducible
    repeat' first
      | assumption
      | apply Word.const
      | apply Word.add
      | apply Word.sub
      | apply Word.mul
      | apply Word.max
      | apply Word.min
      | apply Word.succ
      | apply Word.clog
      | apply Word.log2
      | apply Word.pow
      | apply Word.pow_two
      | apply Field.const
      | apply Word.cast
      | apply Field.add
      | apply Field.mul
      | apply Field.sub
      | apply Field.neg
      | apply Field.inv
      | apply Field.div
      | apply Field.pow)

end RAMLib.Parameters
