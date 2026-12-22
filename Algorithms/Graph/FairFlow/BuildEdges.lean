import Algorithms.Graph.FairFlow.Boundaries
import Algorithms.Matrix.Workspace.Interleave
import Algorithms.Graph.FairFlow.FairProgram

/-! Read the edge page once for the boundary records and reuse its weight column for the fair solver. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open COO Indexed.Boundary
variable {J : Type} [Fintype J] {o : Layered C J}

omit [DecidableEq V] in
theorem endpoint_records (G : Network V E) : Workspace.records G.indexed.coords = cells G.endpoints := by
  rw [cells,endpoints,List.ofFn_eq_map,List.flatMap_map]
  rfl

structure EdgeData (G : Network V E) (a : ℕ) (s : Machine) : Prop where
  graph : Packed a s 2 G.indexed.cells
  addr : Addresses a s 2 (Fintype.card E) 35 56 58 59
  size : Fintype.card V < a

def buildEdges : Workspace.Program :=
  .seq (interleave 35 56 58 59 6) (copyFrom 35 59 4)

omit [DecidableEq V] in
theorem buildEdges_spec (ready : Workspace.Ready w a s) (h : EdgeData G a s) :
    ∃ t, ExecWithin w buildEdges s t (16+22*Fintype.card E) ∧
      Packed a t 6 (cells G.endpoints) ∧ Stored a t 4 (COO.flatten G.cap) ∧
      ∃ m, Changed a s m 6 ∧ Changed a m t 4 := by
  have wide : Fintype.card V < 2^w := by
    have := ready.fit
    have := h.size
    omega
  obtain ⟨m,run,out,e⟩ := interleave_spec (j := 6) (A := G.indexed.coords)
    ready (by decide) wide wide h.addr h.graph
  obtain ⟨t,copy,cap,f⟩ := copyWeights_spec (j := 4) (A := G.indexed.coords)
    (e.ready ready) (by decide) (h.addr.keep e) (e.packed h.graph (by decide))
  rw [endpoint_records] at out
  exact ⟨t,(run.seq copy).mono (by omega),f.packed out (by decide),cap,m,e,f⟩

end GraphAlgorithms.Congestion.Network.Balance
