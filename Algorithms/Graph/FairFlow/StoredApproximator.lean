import Algorithms.Graph.FairFlow.LocateRows

/-! The deterministic continuation leaves the refined approximator in
memory. The same success event certifies its quality on every demand,
independently of any later choice of terminals. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open Traversal Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {w H R endAt : ℕ} {game : Block} {y : RAMLib.Online.Flat.Exit 24}
    {s t : Data real 25}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "B" => G.autoBits
local notation "Q" => G.tableStart

def finishUsing (code : Code real 25) : Code real 25 :=
  .seq (resumeRows code) (rename (localReg 1) finishRows)

def finishApprox (game : Block) := finishUsing (fromGraph game)

def finishCost (n m b R : ℕ) := graphCost n m b R+b*(n*24+12)+39

def finishLimit (p n b : ℕ) := max (bound (p+n) n b) (p+b*n+n+n*n)

structure StoredApproximator (G : Network V E) (H endAt : ℕ) (s t : Data real 25)
    (tape : G.Sample) : Prop where
  certificate : G.Certificate H tape
  rows : OutputsSlice t.mem G.hierarchyBase
    ((G.refined tape).flatMap (Refinement.row (Fintype.equivFin V)))
  keep : ∀ j, 3 ≤ j → j < G.tableStart+signCount G.autoBits (Fintype.card V) ∨ endAt ≤ j →
    t.mem j = s.mem j

theorem StoredApproximator.quality {tape : G.Sample}
    (ok : G.StoredApproximator H endAt s t tape) :
    let k := qualityBound B (confidence B B)
    memberships univ (G.refined tape) = (B+1)*N ∧ G.Approximates (G.refined tape) k ∧
      k ≤ 2^56*(B:ℝ)^7 ∧ G.Evaluates (G.refined tape) k (fairWidth B) :=
  ⟨ok.certificate.refined.2.1,ok.certificate.refined.2.2.1,
    ok.certificate.applications.2.2.2.1,ok.certificate.refined.2.2.2⟩

variable {before : ℕ → ℕ ⊕ ℝ}

theorem RawOutput.approximatorUsing {code : Code real 25} (h : G.RawOutput enumV H y before)
    (state : view (localReg 1) s = y.2)
    (run : BuildRows G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt code)
    (limit : finishLimit G.hierarchyBase N B ≤ endAt) (room : endAt < 2^w) :
    ∃ t, ExecWithin w (finishUsing code) s t (finishCost N (Fintype.card ↥(live G.cap)) B R) ∧
      t.regs 6 = .inl G.hierarchyBase ∧ ∃ tape, G.StoredApproximator H endAt s t tape := by
  obtain ⟨bound,space⟩ := max_le_iff.mp limit
  obtain ⟨tape,cert,u,go,rows,_,loc,dep,fr⟩ := h.hierarchyUsing state run bound room
  have depthFit : depth B < 2^w := by unfold Traversal.bound at bound; omega
  obtain ⟨t,scan,base,out,keep⟩ := loc.refine enumV (G.partitionRows tape) dep rows
    (G.partitionRows_length tape) (by unfold directory; omega) (by unfold Incidences.limit; omega)
    G.normalized_input.pos depthFit (space.trans_lt room)
  refine ⟨t,(go.seq scan).mono (by unfold finishCost; omega),base,tape,cert,out,?_⟩
  intro j lo hj
  refine (keep j ?_).trans (fr j lo hj)
  change j < G.hierarchyBase ∨ G.hierarchyBase+B*N+N+N*N ≤ j
  have start : Q+signCount B N ≤ G.hierarchyBase := by
    unfold hierarchyBase rowsAt Incidences.limit directory
    omega
  omega

theorem RawOutput.approximator (h : G.RawOutput enumV H y before)
    (state : view (localReg 1) s = y.2)
    (run : LocalMask G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt game)
    (limit : finishLimit G.hierarchyBase N B ≤ endAt) (room : endAt < 2^w) :
    ∃ t, ExecWithin w (finishApprox game) s t (finishCost N (Fintype.card ↥(live G.cap)) B R) ∧
      t.regs 6 = .inl G.hierarchyBase ∧ ∃ tape, G.StoredApproximator H endAt s t tape :=
  h.approximatorUsing state (run.buildRows (max_le_iff.mp limit).1 room) limit room

end GraphAlgorithms.Congestion.Network
