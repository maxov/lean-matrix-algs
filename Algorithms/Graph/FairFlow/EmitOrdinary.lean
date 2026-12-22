import Algorithms.Graph.FairFlow.EmitRow
import Algorithms.Graph.Congestion.MeasureRegion

/-! Scan only the selected vertices and their incident edge slots.
Parallel edges retain their order and a loop contributes only at
its source occurrence. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable [Fintype E] {j : ℕ}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)

def emitOrdinary : Block := .loop (belowLength 3 7) emitRow

theorem EdgeInput.ordinary (h : EdgeInput G ord U a q s)
    (cur : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+U.card)) (ptr : s.regs 4 = .inl p)
    (wide : 2 < 2^w) (space : pool ≤ q) (low : q+N ≤ p) (sep : j+U.card ≤ p)
    (room : p+((ordinary G U).flatMap (recordCells U)).length < 2^w)
    (data : OutputsSlice s.mem j (Network.vertices enumV U)) :
    let xs := (ordinary G U).flatMap (recordCells U)
    ∃ t, ExecWithin w emitOrdinary s t (G.regionSize U*22+2) ∧ EdgeInput G ord U a q t ∧
      t.regs 4 = .inl (p+xs.length) ∧ OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  rw [ordinary_records] at room ⊢
  let price := fun v => (Incidences.lists G ord v).length*22+8
  obtain ⟨t,go,ok,_,_,last,out,fr⟩ := Algebraic.Record.transformCost_spec
    (src := 3) (last := 7) (dst := 4) (body := emitRow) (xs := vertexOrder U)
    price (Stable.cell enumV) (rowRecords G ord U) (fun _ => Nat.zero_lt_succ _)
    (EdgeInput G ord U a q) (by
      intro v hv i k d hd src fin dst low' endAt fit _ cell
      have mem := mem_toList.mp ((vertexOrder_perm U).mem_iff.mp hv)
      change i+1 ≤ j+U.card at endAt
      obtain ⟨u,run,hu,next,done,chunk,keep⟩ := hd.emit mem src dst wide space
        (by omega) (by omega) fit cell
      exact ⟨u,run,hu,next,(Frame.saved run 7 rfl).trans fin,done,chunk,keep⟩)
    (by omega : j+U.card < 2^w) room (by rw [← vertices_length enumV U]; rfl)
    (.inl sep) h cur stop ptr data
  have cost := rows_cost_le (Incidences.adjacency ord G) U (by decide : 10 ≤ 22)
  exact ⟨t,go.mono (Nat.add_le_add_right cost 2),ok,last,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional
