import Applications.Cut.Uniform.Fixed.Layout
import Algorithms.Graph.Sweep.Parameters

/-! The entire numerical controller, including the terminal comparison
of the two masks, is uniform in its four input parameters. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim SparseTests Numerical.Board
open RAMLib RAMLib.Parameters RAMLib.Growth
variable {α : Type} {l : ℕ} {E : Context α l} {n m k p : α → ℕ}
namespace Inputs
variable (a : Inputs E n m k p)
include a

theorem prepare_code :
    Template E (fun x => prepare (n x) (m x) (k x) (p x)) := by
  have hn := a.vertices
  have hm := a.edges
  have addr := a.region
  have base := a.rate
  have col := a.columns
  unfold prepare Assembly.preserve Assembly.assemble Assembly.scales Assembly.prepare
    Assembly.edgeArrays Assembly.rawArgs Kernel.unaryArgs Assembly.degree Edges.degreeAt
    Edges.degreeArgs Assembly.halfArgs
  parameter_code <;> parameter_arith

theorem submit_code :
    Template E (fun x => submit (n x) (m x) (k x) (p x)) := by
  have hn := a.vertices
  have dest := a.buffer
  refine .rename _ (.rename _ (.seq ?_ (Assembly.request_template a.vertices a.edges
    (a.rate.add a.edges) ((a.rate.add a.edges).add a.edges) a.buffer (.const 0) a.prec a.confidence)))
  unfold Kernel.fillAt Kernel.unaryArgs
  parameter_code

theorem evaluate_code {v r : α → ℕ} (hv : Word E v) (hr : Word E r) :
    Template E (fun x => evaluate (n x) (m x) (k x) (p x) (v x) (r x)) :=
  .rename _ (Cut.resident_template a.vertices a.edges (.const 1) a.columns hv hr a.rate)

theorem resume_code :
    Template E (fun x => resume (n x) (m x) (k x) (p x)) := by
  have weights := a.region.add a.edges
  have price := Pricing.price_template a.edges weights a.region
    (weights.add (a.edges.add (a.levels.mul a.vertices)))
  have pay := a.evaluate_code a.region a.owner
  have prep := a.prepare_code
  have send := a.submit_code
  simp only [resume,reprice,Pricing.arena]
  parameter_code

theorem rates_code :
    Uniform E (fun x => rates (n x) (m x) (k x) (p x)) :=
  RateLoop.iterations_uniform a.buffer (a.rate.add a.edges) ((a.rate.add a.edges).add a.edges)
    a.vertices a.edges a.confidence a.prec

theorem walk_code :
    Template E (fun x => walkWeights (n x) (m x) (k x) (p x)) := by
  have hm := a.edges
  have col := a.columns
  have next := a.rate.add a.edges
  have buf := a.buffer
  have dst := a.walk
  simp only [walkWeights,Edges.weightedAt,Edges.weightedArgs]
  parameter_code

theorem first_code :
    Uniform E (fun x => firstWalk (n x) (m x) (k x) (p x)) :=
  .seq (.seq (.seq a.rates_code (.cpu a.walk_code))
    (Walk.fresh_uniform a.pool a.vertices a.edges a.confidence a.work a.short))
    (.cpu (.seq (Walk.start_template a.probes a.diagonal a.vertices)
      (Walk.powerLoop_template (.const 1) a.columns a.walk a.pool a.diagonal a.vertices
        a.edges a.confidence a.work a.short)))

theorem fast_code :
    Template E (fun x => fast (n x) (m x) (k x) (p x)) :=
  .seq (Walk.sketch_template (.const 1) a.columns a.walk a.pool a.diagonal a.rate
    a.probes a.sample a.vertices a.edges a.confidence a.work a.short)
    (.rename _ (Pricing.update_template a.edges (a.region.add a.edges) a.region a.scratch
      a.estimates a.quality))

theorem decision_code :
    Template E (fun x => Numerical.Board.branch (n x) (m x) (k x) (p x)) := by
  have hit : Template E (fun x => Numerical.Board.sweep (n x) (m x) (k x) (p x)) :=
    .rename _ (Sweep.resident_template a.vertices a.edges (.const 1) a.columns a.rate
      (a.diagonal.add a.vertices) a.solver a.owner a.cutoff)
  have miss := a.fast_code
  unfold Numerical.Board.branch
  parameter_code

theorem compare_code :
    Template E (fun x => compareMasks (n x) (m x) (k x) (p x)) :=
  .seq (a.evaluate_code a.weights a.owner)
    (.seq (.fixed _) (.seq (a.evaluate_code a.weights a.base)
      (.branch _ (.word _ a.base) (.word _ a.owner))))

theorem play_uniform :
    Uniform E (fun x => play (n x) (m x) (k x) (p x)) := by
  refine .seq (.cpu ?_) (.seq (.loop _ (.seq (.seq a.first_code (.cpu a.decision_code))
    (.cpu a.resume_code))) (.cpu a.compare_code))
  have hm := a.edges
  have scale := a.quality
  unfold setCount
  parameter_code

end Inputs
end UniformCut.RAM.Fixed
