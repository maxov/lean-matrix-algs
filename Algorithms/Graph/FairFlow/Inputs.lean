import Algorithms.Matrix.Workspace.Sparse
import Algorithms.Graph.FairFlow.Theory.PassCost
import Algorithms.Matrix.Workspace.Band
import Algorithms.Graph.FairFlow.EdgeTable
import Algorithms.Matrix.Vector.Pointwise
import Algorithms.Graph.FairFlow.Kernels

/-! Persistent inputs for repeated applications of the two matrices in both directions. Pages 2 and 3 hold the graph and the tests, 4 the capacities and 5 the current demand. The two state vectors live on pages 20 and 21. Higher pages hold temporary results. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

def rate (T : ℕ) : ℝ := 1/(4*T)

def triples {m n z : ℕ} (A : COO m n z) := COO.triplesEnc.encode A.triples

structure Inputs (G : Network V E) (C : I → Finset V) (T w a : ℕ) (s : Machine) : Prop where
  ready : Workspace.Ready w a s
  vertices : get s 34 = .inl (Fintype.card V)
  edges : get s 35 = .inl (Fintype.card E)
  tests : get s 36 = .inl (rows I)
  zero : get s 37 = .inr 0
  one : get s 38 = .inr 1
  rateAt : get s 39 = .inr (rate T)
  count : get s 40 = .inr (steps I T)
  net : Packed a s 2 G.indexed.cells
  testsAt : SparsePage a s 3 (G.balanceTable C)
  capacities : Stored a s 4 (COO.flatten G.cap)
  vsize : Fintype.card V < a
  isize : rows I < a

theorem Inputs.band {j : Page} {p q : Slot} (h : Inputs G C T w a s)
    (e : Band a s t p q j) (lo : 41 ≤ p.val) (le : 5 ≤ j) : Inputs G C T w a t := by
  have reg (i : Slot) (lt : i.val < 41) := e.regs i (lt.trans_le lo)
  exact ⟨e.ready (by omega) h.ready,(reg _ (by decide)).trans h.vertices,
    (reg _ (by decide)).trans h.edges,(reg _ (by decide)).trans h.tests,
    (reg _ (by decide)).trans h.zero,(reg _ (by decide)).trans h.one,
    (reg _ (by decide)).trans h.rateAt,(reg _ (by decide)).trans h.count,
    e.packed h.net (lt_of_lt_of_le (by decide) le),e.sparse h.testsAt (lt_of_lt_of_le (by decide) le),
    e.vector h.capacities (lt_of_lt_of_le (by decide) le),h.vsize,h.isize⟩

theorem Inputs.before {j : Page} (h : Inputs G C T w a s) (e : Before a s t j) (lo : 5 ≤ j) :
    Inputs G C T w a t :=
  h.band (e.band 41 63) (by decide) lo

theorem Inputs.put_field {q : Slot} (h : Inputs G C T w a s) (lo : 41 ≤ q.val) (v : ℝ) :
    Inputs G C T w a (put s q v) :=
  h.band (((Before.refl s 5).band q q).set le_rfl le_rfl v) lo le_rfl

end GraphAlgorithms.Congestion.Network.Balance
