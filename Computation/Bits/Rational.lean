import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! Binary rational operations used in computing norms and geometric budgets. -/
namespace BitComplexity.Binary
open Turing.MultiTapeTM

@[fun_prop] theorem rat_abs :
    ComputableInPolyTime (fun x : ℚ => |x|) encRat encRat :=
  (ComputableInPolyTime.rat_max.comp
    (ComputableInPolyTime.id'.prod ComputableInPolyTime.rat_neg)).of_enc_eq
      fun x => congrArg encRat (show |x| = max x (-x) from abs_eq_max_neg)

@[fun_prop] theorem rat_of_unary :
    ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encUnary encRat :=
  ComputableInPolyTime.rat_natCast.comp ComputableInPolyTime.unary_to_binary

end BitComplexity.Binary
