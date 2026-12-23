import Algorithms.Graph.MaxFlow.Accelerated.Dimensions
import Algorithms.Graph.MaxFlow.Precision
import Computation.Record.Constants

/-! The shared dyadic inverse supplies all tolerance-dependent fields.
Only the dimensions and scale enter the parameter compiler. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Record (Source)
variable {n b w : ℕ} {ε : ℝ} {x : Machine} {u v : Workspace.Cell}

structure Values (n b : ℕ) (ε : ℝ) (u v : Workspace.Cell) (x : Machine) : Prop where
  left : Source.bank x 83 = u
  right : Source.bank x 84 = v
  tolerance : Source.bank x 85 = .inr ε
  factor : Source.bank x 4 = .inr (1+ε)
  count : Source.bank x 5 = .inr (calls b (Setup.inverse ε))
  accuracy : Source.bank x 6 = .inr (RAMLib.BoxSimplex.squarings b
    (iterations (width b) (Setup.inverse ε) (columns n b)))
  length : Source.bank x 7 = .inr (iterations (width b) (Setup.inverse ε) (columns n b))

theorem Values.keep {y : Machine} (h : Values n b ε u v x) (reg : Source.bank y = Source.bank x) :
    Values n b ε u v y :=
  ⟨(congrFun reg _).trans h.left,(congrFun reg _).trans h.right,
    (congrFun reg _).trans h.tolerance,(congrFun reg _).trans h.factor,
    (congrFun reg _).trans h.count,(congrFun reg _).trans h.accuracy,(congrFun reg _).trans h.length⟩

def settings (n b : ℕ) : Workspace.Program :=
  .seq (.op (.copy 1 87)) <| .seq Setup.measureBody <|
  .seq (.op (.alu .add 6 ![2,1])) <| .seq (.op (.const 7 (.rational (b+2 : ℕ)))) <|
  .seq (.op (.alu .add 7 ![7,5])) <| .seq (.op (.const 8 (.rational (precision n b)))) <|
  .seq (.op (.alu .add 8 ![8,5])) <| .seq (.op (.const 9 (.rational (unitIters n b))))
    (.op (.alu .mul 9 ![9,4]))

theorem settings_spec (n w : ℕ) (bp : 0 < b) (pos : 0 < ε) (left : x.regs 85 = u)
    (right : x.regs 86 = v) (ep : x.regs 87 = .inr ε) :
    ∃ y, Exec w (settings n b) x y (4*Setup.exponent ε+14) ∧
      Values n b ε u v y ∧ y.mem = x.mem := by
  obtain ⟨d,go,arg,one,inv,lg,mem⟩ := Setup.measureBody_spec (s := x.set 1 (.inr ε)) w pos rfl
  let j : ℝ := (Setup.inverse ε).log2
  let p : ℝ := (((b+2:ℕ) : ℚ) : ℝ)
  let q : ℝ := ((precision n b : ℚ) : ℝ)
  let m : ℝ := ((unitIters n b : ℚ) : ℝ)
  let y := ((((((d.set 6 (.inr (1+ε))).set 7 (.inr p)).set 7 (.inr (p+j))).set
    8 (.inr q)).set 8 (.inr (q+j))).set 9 (.inr m)).set 9 (.inr (m*Setup.inverse ε))
  have run : Exec w (settings n b) x y (4*Setup.exponent ε+14) := by
    rw [show 4*Setup.exponent ε+14 = 1+((4*Setup.exponent ε+6)+7) by omega]
    unfold settings
    refine (exec_realCopy ep).seq (go.seq ?_)
    exact thenDo 6 (exec_add one arg) <| thenDo 5 (exec_rational w _) <|
      thenDo 4 (exec_add (x := p) (y := j) rfl (by exact lg)) <|
      thenDo 3 (exec_rational w _) <| thenDo 2 (exec_add (x := q) (y := j) rfl (by exact lg)) <|
      thenDo 1 (exec_rational w _) (exec_mul (x := m) (y := Setup.inverse ε) rfl (by exact inv))
  refine ⟨_,run,⟨(Frame.saved run.within 85 rfl).trans left,
    (Frame.saved run.within 86 rfl).trans right,(Frame.saved run.within 87 rfl).trans ep,rfl,
    ?_,?_,?_⟩,mem⟩
  · rw [show (calls b (Setup.inverse ε) : ℝ) = p+j by unfold calls p j; push_cast; ring]
    rfl
  · rw [squarings n b bp,show ((precision n b+(Setup.inverse ε).log2 : ℕ) : ℝ) = q+j by
      unfold q j; push_cast; rfl]
    rfl
  rw [iters,show ((unitIters n b*Setup.inverse ε : ℕ) : ℝ) = m*Setup.inverse ε by
    unfold m; push_cast; rfl]
  rfl

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
