import Applications.Cut.Uniform.Solver.Walk.Loop
import Applications.Cut.Uniform.Solver.Walk.Start
import Applications.Cut.Uniform.Solver.Walk.Sketch
import Applications.Cut.Uniform.Trials.Decoder.Parameters
import Algorithms.Laplacian.Variants.Grid.Parameters
import Computation.Parameters.Root

/-! One reusable walk solver for all sizes and precisions. The same
random table is restored before each power and sketch solve. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Parameters
variable {α : Type} {p : ℕ} {E : Context α p}
  {n m h u g k prec j : α → ℕ}
open Kernel Algebraic Growth
variable {q r c a d l : α → ℕ}

theorem Solve.reuse_template {s : ℕ} (regs : Fin 9 ↪ Fin s)
    (hq : Word E q) (hh : Word E h) (hn : Word E n) (hm : Word E m) (hk : Word E k) :
    Template E (fun x => reuse regs (q x) (h x) (n x) (m x) (k x)) := by
  have copies := logCopies_word hn hk
  have num := Discrete.count_word hn hm copies hk
  have off := Machine.Stream.poolOffset_word hn hm copies
  refine .seq ?_ (.rename _ (Machine.Stream.resident_template hh))
  unfold Machine.Stream.restore copyAt
  parameter_code
  parameter_arith

namespace Walk
theorem size_word (hn : Word E n) (hm : Word E m) (hk : Word E k) :
    Word E (fun x => size (n x) (m x) (k x)) :=
  Discrete.count_word hn hm (logCopies_word hn hk) hk

theorem fresh_uniform (hq : Word E q) (hn : Word E n) (hm : Word E m) (hk : Word E k)
    (hp : Word E prec) (small : Logarithmic E.size prec) :
    Uniform E (fun x => fresh (q x) (n x) (m x) (k x) (prec x)) := by
  have count := size_word hn hm hk
  exact .seq (.generate _ hq count (Discrete.bits_word hn hm (logCopies_word hn hk) hk))
    (Grid.Coordinates.Decoder.batch_uniform _ (hq.add count) hn hm hp small)

theorem start_template (hg : Word E g) (hd : Word E d) (hn : Word E n) :
    Template E (fun x => start (g x) (d x) (n x)) := by
  unfold start fillAt center centerAt unaryArgs copyAt
  parameter_code <;> parameter_arith

theorem solveInto_template (hr : Word E r) (hc : Word E c) (ha : Word E a)
    (hq : Word E q) (hd : Word E d) (hn : Word E n) (hm : Word E m) (hk : Word E k)
    (hp : Word E prec) (small : Logarithmic E.size prec) :
    Template E (fun x => solveInto (r x) (c x) (a x) (q x) (d x) (n x) (m x) (k x) (prec x)) := by
  have tol : Parameters.Field E (fun x => threshold (prec x)) := by
    simp only [threshold,Nat.mul_comm _ 48]
    exact (((Word.const 48).mul hp).castPowTwo (small.mul 48)).inv
  have addr := (hd.add hn).add hn
  unfold solveInto call request
  refine .seq (.seq (.rename _ ?_) (Solve.reuse_template _ hq addr hn hm hk)) ?_
  · exact Machine.Stream.storeRequest_template hn hm (hp.mul (.const (92+13))) (logCopies_word hn hk)
      hk (addr.add (.const 25)) tol hr hc ha hd (hd.add hn)
  unfold Readback.copy Readback.args Readback.setup
  parameter_code
  parameter_arith

theorem powerLoop_template (hr : Word E r) (hc : Word E c) (ha : Word E a)
    (hq : Word E q) (hd : Word E d) (hn : Word E n) (hm : Word E m) (hk : Word E k)
    (hp : Word E prec) (small : Logarithmic E.size prec) :
    Template E (fun x => powerLoop (r x) (c x) (a x) (q x) (d x) (n x) (m x) (k x) (prec x)) := by
  have solve := solveInto_template hr hc ha hq hd hn hm hk hp small
  unfold powerLoop advance test center centerAt unaryArgs Edges.rayleigh Edges.energyAt
    Edges.normArgs Edges.weightedArgs
  parameter_code <;> parameter_arith

theorem sketch_template (hr : Word E r) (hc : Word E c) (ha : Word E a)
    (hq : Word E q) (hd : Word E d) (hl : Word E l) (hg : Word E g) (hu : Word E u)
    (hn : Word E n) (hm : Word E m) (hk : Word E k)
    (hp : Word E prec) (small : Logarithmic E.size prec) :
    Template E (fun x => sketch (r x) (c x) (a x) (q x) (d x) (l x) (g x) (u x)
      (n x) (m x) (k x) (prec x)) := by
  have solve := solveInto_template hr hc ha hq hd hn hm hk hp small
  unfold sketch
  refine .seq ?_ (.rename _ (.runAt hu ?_))
  · unfold probeLoop probe sampleAt Dense.readRow Dense.writeColumn Edges.weightedAt
      Edges.weightedArgs zipAt unaryArgs
    parameter_code <;> parameter_arith
  unfold Tournament.rowsAt Tournament.startRows
  parameter_code <;> parameter_arith

end Walk
end UniformCut.RAM
