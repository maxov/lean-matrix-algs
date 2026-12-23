import Algorithms.Cut.Uniform.SparseTests.Owners.Incumbent
import Algorithms.Cut.Uniform.SparseTests.Pricing.First
import Algorithms.Cut.Uniform.SparseTests.Pricing.Update
import Algorithms.Machine.Parameters.Calls

/-! Address calculations and fixed programs for sparse test ownership,
pricing, weight initialization and updates. -/
noncomputable section
namespace UniformCut.SparseTests
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic
variable {α : Type} {l : ℕ} {E : Context α l}
  {n m k v p r b d : α → ℕ} {K : α → ℚ}

namespace Owners
theorem limit_word (hn : Word E n) (hm : Word E m) (hk : Word E k) :
    Word E (fun x => limit (n x) (m x) (k x)) := by
  unfold limit columns capacity start table fields COO.columns
  parameter_arith

theorem choose_template (hn : Word E n) (hm : Word E m) (hk : Word E k) (hv : Word E v) :
    Template E (fun x => choose (n x) (m x) (k x) (v x)) := by
  have bound := limit_word hn hm hk
  have addr : Word E (fun x => table (m x)) := by
    unfold table fields COO.columns
    parameter_arith
  unfold choose selectTest opening boundary boundaryStart countLabels countStart scoreStart mask maskArgs
  parameter_code <;> parameter_arith

end Owners

namespace Pricing

theorem upper_word (hn : Word E n) (hm : Word E m) (hk : Word E k) (hv : Word E v) :
    Word E (fun x => upper (n x) (m x) (k x) (v x)) := by
  have w : Word E (fun x => workspace (m x+k x*n x) (m x) (m x*(1+2*k x))) := by
    unfold workspace RAM.last RAM.dest RAM.cols RAM.rows
    parameter_arith
  have size := ((Word.const 8).max w.bits).pow_two
    ((Growth.Logarithmic.const 8).max (w.poly.log.add (.const 1)))
  unfold upper privateBits arena
  parameter_arith

theorem price_template (hm : Word E m) (hp : Word E p) (hr : Word E r) (hb : Word E b) :
    Template E (fun x => price (m x) (p x) (r x) (b x)) := by
  refine .seq ?_ (.rename _ (hb.runSlice _ _))
  unfold header clear load
  parameter_code
  parameter_arith

theorem first_template (hn : Word E n) (hm : Word E m) (hk : Word E k) (hv : Word E v) :
    Template E (fun x => first (n x) (m x) (k x) (v x)) := by
  refine .seq ?_ (price_template hm (hv.add hm) hv ((hv.add hm).add (hm.add (hk.mul hn))))
  unfold weights weightArgs
  parameter_code
  parameter_arith

theorem update_template (hm : Word E m) (hp : Word E p) (hr : Word E r)
    (hb : Word E b) (hd : Word E d) (hK : Parameters.Field E K) :
    Template E (fun x => update (m x) (p x) (r x) (b x) (d x) (K x)) := by
  refine .seq ?_ (.seq (.rename _ (hb.runSlice _ _)) ?_)
  · unfold writeUpdate header clear load Record.Prefix.build Encode.column Record.Prefix.rational
      Record.Prefix.word Record.Prefix.copy
    parameter_code <;> parameter_arith
  unfold Readback.dynamic Readback.setup
  parameter_code

end Pricing
end UniformCut.SparseTests
