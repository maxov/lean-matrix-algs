import Algorithms.Cut.Uniform.Trials.Decoder.Online
import Algorithms.Machine.Parameters.Lowering

/-! Uniform inverse sampling. The grid, mesh and ticket widths are
computed from the runtime precision. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open RAMLib RAMLib.Algebraic RAMLib.Parameters RAMLib.Approximation
variable {α : Type} {p l : ℕ} {E : Context α p} {h n m r len : α → ℕ}

theorem setup_template (kind : Bool) (hn : Parameters.Word E n) (hm : Parameters.Word E m)
    (hr : Parameters.Word E r) (hh : Parameters.Word E h) (hl : Parameters.Word E len)
    (small : Growth.Logarithmic E.size r) :
    Template E (fun x => setup (n x) (m x) (r x) (h x) (len x) kind) := by
  have power (a b : ℕ) : Parameters.Word E (fun x => 2^(a*r x+b)) :=
    (((Parameters.Word.const a).mul hr).add (.const b)).pow_two ((small.mul a).add (.const b))
  have w := power 59 5
  have u := power 7 3
  have v := power 54 1
  have z := power 54 3
  have gridTerms : Parameters.Word E (fun x => (grid (n x) (m x) (r x) kind).terms) := by
    cases kind <;> simp only [grid,terms,radius,width,Bool.false_eq_true,↓reduceIte] <;> parameter_arith
  unfold setup compute load natural
  have wide : Parameters.Word E (fun x => 2^width (r x)) := w
  have rad : Parameters.Word E (fun x => radius (r x)) := by
    unfold radius width
    parameter_arith
  parameter_code
  parameter_arith

theorem program_template (hn : Parameters.Word E n) (hm : Parameters.Word E m)
    (hr : Parameters.Word E r) (small : Growth.Logarithmic E.size r) :
    Template E (fun x => program (n x) (m x) (r x)) :=
  .seq (.seq (setup_template true hn hm hr (.const 0) hn small) (.fixed _))
    (.seq (.seq (setup_template false hn hm hr hn
      (((Parameters.Word.const 72).mul hr).mul hn) small) (.fixed _)) (.fixed _))

theorem batch_uniform (a : Fin 9 ↪ Fin l) (hh : Parameters.Word E h)
    (hn : Parameters.Word E n) (hm : Parameters.Word E m)
    (hr : Parameters.Word E r) (small : Growth.Logarithmic E.size r) :
    Uniform E (fun x => batch a (h x) (n x) (m x) (r x)) := by
  refine .seq (.generate a (hh.add (.const 38)) ?_ ?_)
    (.cpu (.rename _ (.runAt hh (program_template hn hm hr small))))
  · unfold count
    parameter_arith
  · unfold width
    parameter_arith

end UniformCut.Grid.Coordinates.Decoder
