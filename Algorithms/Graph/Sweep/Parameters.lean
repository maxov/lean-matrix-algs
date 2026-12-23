import Algorithms.Graph.Sweep.Resident
import Algorithms.Graph.Cut.Resident
import Algorithms.Machine.Parameters.Calls

/-! Sweep and evaluation on resident columns with runtime addresses. -/
noncomputable section
namespace GraphAlgorithms
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Parameters
variable {α : Type} {l : ℕ} {E : Context α l}
    {n m r c a p h d : α → ℕ} {A : α → ℚ}

theorem Cut.resident_template (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hc : Word E c) (ha : Word E a) (hp : Word E p) (hh : Word E h) :
    Template E (fun x => resident (n x) (m x) (r x) (c x) (a x) (p x) (h x)) := by
  unfold resident Edges.rayleighAt Edges.energyAt Edges.weightedArgs Edges.normArgs
  parameter_code

theorem Sweep.resident_template (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hc : Word E c) (ha : Word E a) (hp : Word E p) (hh : Word E h) (hd : Word E d)
    (hA : Parameters.Field E A) :
    Template E (fun x => resident (n x) (m x) (r x) (c x) (a x) (p x) (h x) (d x) (A x)) := by
  refine .seq ?_ (.seq (.rename _ (hh.runSlice _ _)) ?_)
  · unfold prepare EnergyInput.write Record.Prefix.build Record.Prefix.interleave Record.gather
      Record.select Record.Prefix.triple Record.Prefix.fetch Encode.column Record.Prefix.copy
      Record.Prefix.word Record.Prefix.rational
    parameter_code
    parameter_arith
  unfold Readback.copy Readback.args Readback.setup
  parameter_code

end GraphAlgorithms
