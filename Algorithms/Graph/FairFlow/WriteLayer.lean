import Algorithms.Graph.FairFlow.Shipments
import Algorithms.Matrix.Sparse.Diffusion.Run

/-! The matrix kernel accepts exactly the physical local transfers
and emits the record expected by history replay. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms COO.Diffusion RAMLib Finset
variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset V} {us : List (Shipment V)}
    {d : V → ℝ}

theorem layerWriter (w r endAt : ℕ) : LayerWriter V w 97 r endAt COO.Diffusion.run := by
  intro A d us p j s h head zero src ptr base low room cap fit col data
  let x := localMass A d
  let mat := shipmentsTable A us
  have input : OutputsSlice s.mem (r+roundRegs.length) (COO.triplesEnc.encode mat.triples) := by
    unfold mat
    rw [h.triples]
    exact data
  have weight : Holds s p x := by
    have eq : x = COO.pack A d ∘ physical A := by
      funext i
      simp [x,localMass,COO.pack,physical]
    rw [eq]
    exact (column_iff _).mp col
  have size := Fintype.card_coe A
  have count := congrArg List.length h.restrict
  have length : COO.height (COO.restrictStream A A us).length = (localCells A us).length := by
    rw [count,localCells_length]
    unfold COO.height COO.weights COO.columns
    omega
  have cells : COO.Diffusion.cells mat (x+x) = layerCells A d us := by
    have eq : x+x = localMass A (fun v => 2*d v) := by
      funext i
      simp [x,localMass,two_mul]
    rw [eq]
    exact h.cells d
  obtain ⟨t,go,out,addr,keep,rest⟩ := COO.Diffusion.run_spec (w := w) (A := mat)
    (by rwa [size]) zero src ptr base (by rwa [size]) (by rw [cells]; omega)
    (by rw [length]; omega) input weight
  rw [cells] at out addr rest
  rw [size] at rest
  rw [size,count] at go
  exact ⟨t,go.mono (by omega),out,addr,keep,fun k hk => rest k (by omega) (by omega)⟩

end GraphAlgorithms.Congestion.Network.Traversal
