import Applications.Cut.Uniform.Reference.Play
import Applications.Cut.Uniform.Solver.Fixed.Rate
import Applications.Cut.Uniform.Solver.Fixed.Walk
import Applications.Cut.Uniform.SparseTests.Parameters

/-! Addresses and numerical parameters of the uniform cut controller.
Only the dimensions, number of levels and starting address are needed. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim SparseTests Numerical.Board
open RAMLib RAMLib.Parameters RAMLib.Growth
variable {α : Type} {l : ℕ} {E : Context α l} {n m k p : α → ℕ}

structure Inputs (E : Context α l) (n m k p : α → ℕ) : Prop where
  vertices : Word E n
  edges : Word E m
  levels : Word E k
  base : Word E p

namespace Inputs
variable (a : Inputs E n m k p)
include a

theorem columns : Word E (fun x => COO.columns (m x)) :=
  (a.edges.add (.const 1)).add (.const 1)

theorem weights : Word E (fun x => p x+n x+COO.weights (m x)) :=
  (a.base.add a.vertices).add ((a.columns.add a.edges).add (.const 1))

theorem region : Word E (fun x => p x+n x+COO.width (m x)) :=
  (a.base.add a.vertices).add ((((a.columns.add a.edges).add (.const 1)).add a.edges).add (.const 1))

theorem owner : Word E (fun x => Owners.limit (n x) (m x) (k x)) :=
  Owners.limit_word a.vertices a.edges a.levels

theorem rate : Word E (fun x => rateBase (n x) (m x) (k x) (p x)) :=
  Pricing.upper_word a.vertices a.edges a.levels a.region

theorem buffer : Word E (fun x => Assembly.buffer (n x) (m x) (rateBase (n x) (m x) (k x) (p x))) :=
  ((a.rate.add a.edges).add a.edges).add a.vertices

theorem work : Word E (fun x => Work.precision (n x) Work.onlineExponent 5) :=
  (Word.const (3*Work.onlineExponent+5+4)).mul a.vertices.bits

theorem short : Logarithmic E.size (fun x => Work.precision (n x) Work.onlineExponent 5) :=
  (a.vertices.poly.log.add (.const 1)).mul _

theorem prec : Word E (fun x => Numerical.Board.precision (n x)) := a.work.mul (.const (92+13))

theorem confidence : Word E (fun x => tickets (n x)) := by
  have hn := a.vertices
  unfold tickets Adaptive.confidence Retry.slots Work.bits
  parameter_arith

theorem walk : Word E (fun x => walkAt (n x) (m x) (k x) (p x)) := a.buffer.add a.vertices

theorem pool : Word E (fun x => poolAt (n x) (m x) (k x) (p x)) := a.walk.add a.edges

theorem probes : Word E (fun x => Walk.probesAt (poolAt (n x) (m x) (k x) (p x))
    (n x) (m x) (tickets (n x))) :=
  (a.pool.add (Walk.size_word a.vertices a.edges a.confidence)).add (.const 38)

theorem diagonal : Word E (fun x => diagonalAt (n x) (m x) (k x) (p x)) :=
  a.probes.add (a.vertices.add (((Word.const 72).mul a.work).mul a.vertices))

theorem solver : Word E (fun x => walkSolver (n x) (m x) (k x) (p x)) :=
  (a.diagonal.add a.vertices).add a.vertices

theorem span : Word E (fun x => 2^ticketWidth (n x)) :=
  ((Word.const 2100000).mul a.vertices.bits).pow_two ((a.vertices.poly.log.add (.const 1)).mul _)

theorem sample : Word E (fun x => sampleBase (n x) (m x) (k x) (p x)) :=
  (a.solver.add (.const 25)).add a.span

theorem scratch : Word E (fun x => updateBase (n x) (m x) (k x) (p x)) :=
  (a.sample.add (.const 24)).add a.span

theorem estimates : Word E (fun x => estimateAt (n x) (m x) (k x) (p x)) :=
  (a.sample.add (.const 24)).add (a.edges.mul ((Word.const 72).mul a.work))

theorem cutoff : Parameters.Field E (fun x => threshold (n x)) :=
  (((Word.const 1444).mul a.vertices.bits).sqrtCast.add (.const 1)).div (.const 16)

theorem quality : Parameters.Field E (fun x => parameter (k x)) := by
  have hk := a.levels
  simp only [parameter,Congestion.Network.qualityRat,Congestion.Network.confidence,
    Congestion.Network.depth,Congestion.Network.gameRounds]
  parameter_arith

end Inputs
end UniformCut.RAM.Fixed
