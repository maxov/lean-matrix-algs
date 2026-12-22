import Algorithms.Graph.FairFlow.ArrangeArcs
import Algorithms.Graph.FairFlow.FromArcs

/-! A regional call from just the interleaved edge stream, its
end pointer, selected vertices and the shared partition tables. -/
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

variable {b : ℕ} {factor : ℚ}
local notation "answer" => candidate G b ps U c nn
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def fromStream (b : ℕ) (factor : ℚ) : Block := .seq arrange (fromArcs b factor)

theorem fromStream_spec (pos : 0 < b) (depth : ps.length ≤ b)
    (ok : G.ComputedCall factor b ps U c nn) (src : StreamInput s p q r a U.card m ps.length N)
    (data : TestTables G ps r w s.mem) (nonempty : 0 < N)
    (input : OutputsSlice s.mem q (Network.vertices enumV U))
    (stream : OutputsSlice s.mem p (arcRecords G U c))
    (lo : q+U.card ≤ p) (space : p+Segment.space size ≤ a) (hi : a+N ≤ r) :
    ∃ t, ExecWithin w (fromStream b factor) s t (21*m+45+(ownerTime U.card ps.length +
        (setupTime U.card ps.length+1+10*G.scheduledFee b ps U c factor))) ∧
      t.mem (p+24+59) = .inr 1 ∧
      OutputsSlice t.mem (Segment.page p size 17) (flags U (leaves answer.1)) ∧
      OutputsSlice t.mem (Segment.page p size 19)
        ((edges G ord (regionOrder U) c nn).map (fun i => .inr (answer.2 i))) ∧
      (∀ j, j < p ∨ a+N ≤ j → t.mem j = s.mem j) ∧
      t.regs 19 = .inl p ∧ t.regs 1 = .inl 1 ∧ t.regs 21 = .inl U.card ∧
      t.regs 20 = .inl m ∧ t.regs 6 = .inl size := by
  have fit := data.fit
  obtain ⟨d,go,sources,ptr,arcs,vert,graph,keep⟩ :=
    arrange_spec src stream lo space hi (by omega : r < 2^w)
  obtain ⟨t,call,bit,cut,flow,fr,regs⟩ := fromArcs_spec pos depth ok sources ptr arcs vert
    (data.keep (fun j hj => keep j (by omega))) nonempty
    (Algebraic.Record.keepSlice input (fun j _ hj => keep j (.inl (by
      rw [vertices_length] at hj
      omega)))) graph lo space hi
  exact ⟨t,go.seq call,bit,cut,flow,fun j hj => (fr j hj).trans (keep j (by omega)),regs⟩

end GraphAlgorithms.Congestion.Network.Regional
