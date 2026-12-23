import Algorithms.Graph.MaxFlow.Pages
import Algorithms.Graph.FairFlow.Pipeline

/-! The hierarchy builder leaves the scale, original edge indices and
compact graph in its input area. Save them and convert the actual rows
above all solver pages before releasing the builder's memory. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open LevelOrder Balance
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {u v : V} {ps : List (V → V)} {w r D T L M : ℕ} {δ c : ℝ} {s : Machine}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "P" => COO.height (Fintype.card E)-1

def compactSize (m : ℕ) := 2+m+COO.height m

variable (G) in
def compactData := Sum.inr G.unitCap ::
  (indexEnc.encode (indices G.liveIndex) ++ G.solverGraph.indexed.cells)

omit [DecidableEq V] in
theorem compact_length : G.preparedCells = Sum.inl B :: Sum.inl N :: compactData G ∧
    (compactData G).length = compactSize A := by
  refine ⟨by rw [compactData,solverGraph_indexed]; rfl,?_⟩
  rw [compactData,List.length_cons,List.length_append,index_length,Graph.cells,COO.triples_length]
  unfold compactSize
  omega

omit [DecidableEq V] in
theorem compact_end : (P)+2+compactSize A = G.tableStart := by
  have h := G.preparedCells_end
  rw [compact_length.1,List.length_cons,List.length_cons,compact_length.2] at h
  omega

def stage (n m k x q r : ℕ) : Workspace.Program :=
  .seq (transfer x (r+67) (compactSize m))
    (convert n k q (ownerBase r m))

def stageTime (n m k : ℕ) := (7*compactSize m+7) + conversionTime n k

theorem stage_spec (len : ps.length = B+1)
    (input : OutputsSlice s.mem r (request G u v D T L M δ c))
    (data : OutputsSlice s.mem ((P)+2) (compactData G))
    (rows : OutputsSlice s.mem G.hierarchyBase (ps.flatMap (Refinement.row (Fintype.equivFin V))))
    (past : G.tableStart ≤ r) (low : G.hierarchyBase+(B+1)*N ≤ r)
    (hm : Fintype.card E < 2^w) (room : endAt r N A (B+1) < 2^w) :
    ∃ t, ExecWithin w (stage N A (B+1) ((P)+2) G.hierarchyBase r) s t
      (stageTime N A (B+1)) ∧ Staged G u v ps r D T L M δ c t ∧
      ∀ j, endAt r N A (B+1) ≤ j → t.mem j = s.mem j := by
  have eq : r+67+compactSize A = ownerBase r A := by unfold compactSize ownerBase; omega
  have bound := compact_end (G := G)
  have hk : A < 2^w := by unfold endAt ownerBase at room; omega
  have hn : N < 2^w := by unfold endAt ownerSize at room; rw [Nat.succ_mul] at room; omega
  have valid : Record.Valid w (compactData G) := by
    have ok := Edges.reduced_valid G.indexed G.liveIndex hn hm hk
    rw [Edges.reduced,G.indexed_unit,G.retained_coords] at ok
    rw [compactData,solverGraph_indexed]
    intro x hx
    exact ok x (List.mem_cons_of_mem _ hx)
  unfold endAt at room
  obtain ⟨d,move,out,fr⟩ := transfer_spec (p := r+67) (by omega : 1 < 2^w)
    (by omega) (by omega) (.inl (by omega)) data compact_length.2 valid
  have keep := Record.keepSlice (other := d.mem) input (by
    intro j _ hj
    rw [request_length] at hj
    exact fr j (by omega))
  obtain ⟨t,run,owners,rest⟩ := convert_spec (s := d) len room (by omega)
    (Record.keepSlice rows (by
      intro j _ hj
      rw [Record.cells_length _ (Refinement.row_length _),len] at hj
      exact fr j (by omega)))
  have all := joinSlices keep (r := compactData G) (by rw [request_length]; exact out)
  have stored := Record.keepSlice (other := t.mem) all (by
    intro j _ hj
    rw [List.length_append,request_length,compact_length.2] at hj
    exact rest j (.inl (by omega)))
  have shape : request G u v D T L M δ c ++ compactData G =
      (head N A (B+1) D T L M δ c ++ keys (terminals u v)) ++
      (Expanded.params G.liveIndex G.unitCap ++ G.solverGraph.indexed.cells) := by
    simp [request,compactData,Expanded.params]
  rw [shape] at stored
  obtain ⟨config,tail⟩ := splitCells stored
  rw [show (head N A (B+1) D T L M δ c ++ keys (terminals u v)).length = 66 by
    simp [head,keys]] at tail
  obtain ⟨params,graph⟩ := splitCells tail
  rw [params_length] at graph
  refine ⟨_,move.seq run,⟨config,params,graph,owners⟩,?_⟩
  intro j hj
  unfold endAt ownerSize at hj
  exact (rest j (.inr hj)).trans (fr j (.inr (by omega)))

end GraphAlgorithms.Congestion.Network.MaxFlow
