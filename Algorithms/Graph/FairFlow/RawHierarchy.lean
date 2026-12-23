import Algorithms.Graph.FairFlow.SampleHierarchy
import Algorithms.Graph.FairFlow.Refined
import Algorithms.Graph.FairFlow.Pages

/-! Resume a successful online run in an extended register bank. The
same tape witnesses the stored rows and the simultaneous approximation
and solver guarantees after refinement. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Traversal
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {w H R endAt : ℕ} {game : Block} {y : RAMLib.Online.Flat.Exit 24}
    {s : Data real 25}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "B" => G.autoBits
local notation "Q" => G.tableStart

def hierarchyBase (G : Network V E) :=
  rowsAt G.tableStart G.autoBits (Fintype.card V) (Fintype.card ↥(live G.cap))

variable {before : ℕ → ℕ ⊕ ℝ}

theorem RawOutput.hierarchyUsing {code : Code real 25} (h : G.RawOutput enumV H y before)
    (state : view (localReg 1) s = y.2)
    (run : BuildRows G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt code)
    (limit : bound (G.hierarchyBase+N) N B ≤ endAt) (room : endAt < 2^w) :
    ∃ tape : G.Sample, G.Certificate H tape ∧
      ∃ t, ExecWithin w (resumeRows code) s t (graphCost N (Fintype.card ↥(live G.cap)) B R+23) ∧
        OutputsSlice t.mem G.hierarchyBase
          ((id::G.partitionRows tape).flatMap (Refinement.row enumV)) ∧
        t.regs 24 = .inl 0 ∧
        Locations N (directory Q B N)
          (Incidences.limit (directory Q B N) N (Fintype.card ↥(live G.cap))) t ∧
        t.mem (directory Q B N-2) = .inl (depth B) ∧
        ∀ j, 3 ≤ j → j < Q+signCount B N ∨ endAt ≤ j → t.mem j = s.mem j := by
  obtain ⟨bits,size,_,index,edges⟩ := h.compact
  obtain ⟨_,_,_,ptr,tape,cert,signs⟩ := h
  have len := (index_slice (s := y.2)).mp index |>.1
  rw [← state] at bits size len edges ptr signs
  rw [← G.solverGraph_indexed] at edges
  exact ⟨tape,cert,run.afterSampling cert.construction.1 ptr bits size len edges signs
    (by rw [tableStart,signBase_eq]; unfold edgeBase; omega) G.normalized_input.pos limit room⟩

theorem RawOutput.hierarchy (h : G.RawOutput enumV H y before)
    (state : view (localReg 1) s = y.2)
    (run : LocalMask G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt game)
    (limit : bound (G.hierarchyBase+N) N B ≤ endAt) (room : endAt < 2^w) :
    ∃ tape : G.Sample, G.Certificate H tape ∧
      ∃ t, ExecWithin w (afterSampling game) s t (graphCost N (Fintype.card ↥(live G.cap)) B R+23) ∧
        OutputsSlice t.mem G.hierarchyBase
          ((id::G.partitionRows tape).flatMap (Refinement.row enumV)) ∧
        t.regs 24 = .inl 0 ∧
        Locations N (directory Q B N)
          (Incidences.limit (directory Q B N) N (Fintype.card ↥(live G.cap))) t ∧
        t.mem (directory Q B N-2) = .inl (depth B) ∧
        ∀ j, 3 ≤ j → j < Q+signCount B N ∨ endAt ≤ j → t.mem j = s.mem j :=
  h.hierarchyUsing state (run.buildRows limit room) limit room

end GraphAlgorithms.Congestion.Network
