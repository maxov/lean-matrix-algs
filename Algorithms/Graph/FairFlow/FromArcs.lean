import Algorithms.Graph.FairFlow.FillOwners
import Algorithms.Graph.FairFlow.RegionalPayload

/-! Execute a regional proposal from the selected vertices, global
partitions and local arc arrays. No owner input is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

open RAMLib.Registers
variable {b : ℕ} {factor : ℚ}
local notation "answer" => candidate G b ps U c nn
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def solverSlots : Fin 11 ↪ Reg :=
  ⟨![19,1,21,20,18,5,6,7,8,9,10],by unfold Function.Injective; decide⟩

def fromArcs (b : ℕ) (factor : ℚ) : Block :=
  .seq ownerProgram (Registers.rename solverSlots (fromPayload b factor))

theorem fromArcs_spec (pos : 0 < b) (depth : ps.length ≤ b)
    (ok : G.ComputedCall factor b ps U c nn) (src : Sources s p q r a U.card m ps.length N)
    (ptr : s.regs 19 = .inl p) (arcs : s.regs 20 = .inl m) (leavesAt : s.regs 21 = .inl U.card)
    (data : TestTables G ps r w s.mem) (nonempty : 0 < N)
    (input : OutputsSlice s.mem q (Network.vertices enumV U))
    (graph : OutputsSlice s.mem (Segment.page p size 2) (arcCells G U c))
    (lo : q+U.card ≤ p) (space : p+Segment.space size ≤ a) (hi : a+N ≤ r) :
    ∃ t, ExecWithin w (fromArcs b factor) s t (ownerTime U.card ps.length +
        (setupTime U.card ps.length+1+10*G.scheduledFee b ps U c factor)) ∧
      t.mem (p+24+59) = .inr 1 ∧
      OutputsSlice t.mem (Segment.page p size 17) (flags U (leaves answer.1)) ∧
      OutputsSlice t.mem (Segment.page p size 19)
        ((edges G ord (regionOrder U) c nn).map (fun i => .inr (answer.2 i))) ∧
      (∀ j, j < p ∨ a+N ≤ j → t.mem j = s.mem j) ∧
      t.regs 19 = .inl p ∧ t.regs 1 = .inl 1 ∧ t.regs 21 = .inl U.card ∧
      t.regs 20 = .inl m ∧ t.regs 6 = .inl size := by
  obtain ⟨d,go,payload,keep⟩ := fillOwners src data nonempty input graph lo space hi
  have saved := Frame.saved go
  have start : Start (view solverSlots d) p U.card m (ps.length+1) :=
    ⟨(saved 19 rfl).trans ptr,(saved 1 rfl).trans src.one,(saved 21 rfl).trans leavesAt,
      (saved 20 rfl).trans arcs,(saved 18 rfl).trans src.levels⟩
  have fit := data.fit
  obtain ⟨u,run,bit,cut,flow,fr,base,one,n,e,stride⟩ :=
    fromPayload_spec (w := w) pos depth ok start payload (by omega)
  have regs := Registers.read solverSlots d u
  exact ⟨_,go.seq (Registers.within solverSlots run),bit,cut,flow,
    fun j hj => (fr j (by omega)).trans (keep j hj),
    (regs 0).trans base,(regs 1).trans one,(regs 2).trans n,(regs 3).trans e,(regs 6).trans stride⟩

end GraphAlgorithms.Congestion.Network.Regional
