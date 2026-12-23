import Applications.Cut.Uniform.Solver.Iterations
import Applications.Cut.Uniform.Rounding.Counters
import Algorithms.Laplacian.Variants.Grid.Parameters

/-! A single loop for all rate solves. The first solve consumes the
existing request. Subsequent requests read their multiplier from the
runtime iteration number. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Parameters
variable {α : Type} {p : ℕ} {E : Context α p}
  {n m h u g k bits j : α → ℕ}

theorem Solve.call_uniform {l : ℕ} (a : Fin 9 ↪ Fin l)
    (hh : Word E h) (hn : Word E n) (hm : Word E m) (hk : Word E k) :
    Uniform E (fun x => call a (h x) (n x) (m x) (k x)) :=
  .seq (Machine.Stream.draw_uniform a hh hn hm (logCopies_word hn hk) hk)
    (.cpu (.rename _ (Machine.Stream.resident_template hh)))

namespace RateLoop

theorem rounds_word (hn : Word E n) : Word E (fun x => rounds (n x)) := by
  simp only [rounds,Counters.iters_eq,List.length_finRange]
  parameter_arith

theorem rounds_log (hn : Word E n) : Growth.Logarithmic E.size (fun x => rounds (n x)) := by
  simp only [rounds,Counters.iters_eq,List.length_finRange]
  exact (hn.clog.max (.const 2)).poly.clog

theorem advance_uniform (hh : Word E h) (hn : Word E n) (hm : Word E m) (hk : Word E k)
    (hp : Word E bits) :
    Uniform E (fun x => advance (h x) (n x) (m x) (k x) (bits x)) := by
  refine .seq (Solve.call_uniform sampler ((hh.add hn).add hn) hn hm hk) (.cpu ?_)
  unfold update feedback Readback.copy Readback.args Readback.setup
  parameter_code

end RateLoop

theorem Assembly.request_template (hn : Word E n) (hm : Word E m)
    (hu : Word E u) (hg : Word E g) (hh : Word E h) (hj : Word E j)
    (hp : Word E bits) (hk : Word E k) :
    Template E (fun x => request (n x) (m x) (u x) (g x) (h x) (j x) (bits x)
      (logCopies (n x) (k x)) (k x)) := by
  have rounds := RateLoop.rounds_word hn
  have mul : Parameters.Field E (fun x => multiplier (n x) (j x)) := by
    unfold multiplier
    parameter_arith
  have tol : Parameters.Field E (fun x => tolerance (n x) (m x)) := by
    unfold tolerance
    parameter_arith
  unfold request
  refine .seq ?_ (.seq ?_ ?_)
  · unfold Kernel.invertInto Kernel.unaryArgs
    parameter_code
  · unfold Kernel.scaleInto Kernel.unaryArgs
    parameter_code
    parameter_arith
  apply Machine.Stream.storeRequest_template hn hm hp (logCopies_word hn hk) hk _ tol
  all_goals simp only [next,columns,COO.columns]
  all_goals parameter_arith

namespace RateLoop

theorem iterations_uniform (hh : Word E h) (hu : Word E u) (hg : Word E g)
    (hn : Word E n) (hm : Word E m) (hk : Word E k) (hp : Word E bits) :
    Uniform E (fun x => iterations (h x) (u x) (g x) (n x) (m x) (k x) (bits x)) := by
  let body (x : α) := iteration (h x) (u x) (g x) (n x) (m x) (k x) (bits x)
  let count (x : α) := rounds (n x)-1
  have tail : Uniform E (fun x => Online.Flat.Block.sequence (body x) 1 (count x)) := by
    have size : Word E count := (rounds_word hn).sub (.const 1)
    apply Uniform.sequence body 1 size ((rounds_log hn).mono fun _ => Nat.sub_le ..)
    refine .seq (.cpu ?_) (advance_uniform (hh.indexed count) (hn.indexed count)
      (hm.indexed count) (hk.indexed count) (hp.indexed count))
    simp only [args,Nat.add_eq_zero_iff,one_ne_zero,false_and,ite_false]
    exact .rename _ (Assembly.request_template (hn.indexed count) (hm.indexed count)
      (hu.indexed count) (hg.indexed count) (hh.indexed count)
      ((Word.const 1).add size.index) (hp.indexed count) (hk.indexed count))
  have first : Uniform E (fun x => body x 0) :=
    .seq (.cpu (.fixed .skip)) (advance_uniform hh hn hm hk hp)
  have eq (x : α) : iterations (h x) (u x) (g x) (n x) (m x) (k x) (bits x) =
      Online.Flat.Block.seq (body x 0) (Online.Flat.Block.sequence (body x) 1 (count x)) := by
    have pos : 1 ≤ rounds (n x) := le_max_left ..
    unfold iterations
    rw [show rounds (n x) = count x+1 by unfold count; omega]
    rfl
  simp only [eq]
  exact first.seq tail

end RateLoop
end UniformCut.RAM
