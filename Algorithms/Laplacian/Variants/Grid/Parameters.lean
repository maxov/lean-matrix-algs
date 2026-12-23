import Algorithms.Machine.Parameters.Calls
import Algorithms.Laplacian.Variants.Grid.Online
import Algorithms.Laplacian.Variants.Grid.Request

/-! Runtime parameters for discrete elimination and checked solves.
The random buffer and the request use the same computed dimensions. -/
noncomputable section
namespace GraphAlgorithms.Elim
open MatrixAlgorithms RAMLib RAMLib.Parameters
variable {α : Type} {p l : ℕ} {E : Context α p}
  {h n m r k : α → ℕ}

theorem logCopies_word (hn : Word E n) (hk : Word E k) :
    Word E (fun x => logCopies (n x) (k x)) := by
  unfold logCopies levels
  parameter_arith

namespace Incidence.Discrete

theorem bits_word (hn : Word E n) (hm : Word E m) (hr : Word E r) (hk : Word E k) :
    Word E (fun x => bits (n x) (m x) (r x) (k x)) := by
  unfold bits resolution
  parameter_arith

theorem alphabet_word (hn : Word E n) (hm : Word E m) (hr : Word E r) (hk : Word E k) :
    Word E (fun x => alphabet (n x) (m x) (r x) (k x)) := by
  have w : Word E (fun x => resolution (n x) (m x) (r x) (k x)) := by
    unfold resolution
    parameter_arith
  exact (bits_word hn hm hr hk).pow_two ((Growth.Logarithmic.const 1).add w.poly.clog)

theorem limit_word (hn : Word E n) (hm : Word E m) (hr : Word E r) (hk : Word E k) :
    Word E (fun x => limit (n x) (m x) (r x) (k x)) := by
  unfold limit drawLimit levels
  parameter_arith

theorem count_word (hn : Word E n) (hm : Word E m) (hr : Word E r) (hk : Word E k) :
    Word E (fun x => count (n x) (m x) (r x) (k x)) := by
  have := limit_word hn hm hr hk
  unfold count
  parameter_arith

end Incidence.Discrete

namespace Incidence.Machine.Stream
open Online Algebraic

theorem poolOffset_word (hn : Word E n) (hm : Word E m) (hr : Word E r) :
    Word E (fun x => poolOffset (n x) (m x) (r x)) := by
  simp only [poolOffset,Arena.pool,Arena.v,Arena.u,COO.width,COO.height,COO.weights,COO.columns]
  parameter_arith

theorem draw_uniform (a : Fin 9 ↪ Fin l) (hh : Word E h) (hn : Word E n)
    (hm : Word E m) (hr : Word E r) (hk : Word E k) :
    Parameters.Uniform E (fun x => draw a (h x) (n x) (m x) (r x) (k x)) :=
  .generate a ((hh.add (.const 25)).add (poolOffset_word hn hm hr))
    (Discrete.count_word hn hm hr hk) (Discrete.bits_word hn hm hr hk)

theorem resident_template (hh : Word E h) :
    Template E (fun x => resident (h x)) := hh.runSlice _ _

variable {u : α → Refinement.Columns} {bits : α → ℕ} {tol : α → ℚ}

theorem storeRequest_template (hn : Word E n) (hm : Word E m)
    (hp : Word E bits) (hr : Word E r) (hk : Word E k) (hh : Word E h)
    (ht : Parameters.Field E tol) (row : Word E (fun x => (u x).row))
    (col : Word E (fun x => (u x).col)) (weight : Word E (fun x => (u x).weight))
    (shift : Word E (fun x => (u x).shift)) (rhs : Word E (fun x => (u x).rhs)) :
    Template E (fun x => storeRequest (u x) (n x) (m x) (bits x) (r x) (k x) (h x) (tol x)) := by
  have alphabet := Discrete.alphabet_word hn hm hr hk
  have lim := Discrete.limit_word hn hm hr hk
  unfold storeRequest Refinement.Columns.write Edges.encode Encode.column
    Record.Prefix.build Record.Prefix.word Record.Prefix.copy Record.Prefix.rational
  parameter_code

end Incidence.Machine.Stream
end GraphAlgorithms.Elim
