import Algorithms.Graph.FairFlow.Continue
import Algorithms.Graph.FairFlow.StoredApproximator

/-! Run from the original graph encoding through halt. The returned
word points at the first of the refined rows. A timeout, a fault or
a false answer all count against the same failure budget. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {w H R T endAt : ℕ}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "B" => G.autoBits
local notation "Q" => G.tableStart
open Traversal
local notation "Builder" => GenericRAM.Code GenericRAM.Algebraic.real 25

def programUsing (code : Builder) := (withSigns (finishUsing code)).program 6

def approxProgram (game : MatrixAlgorithms.Block) := programUsing (fromGraph game)

def approxTime (G : Network V E) (R : ℕ) :=
  inputTime G.autoBits (Fintype.card V) (Fintype.card E) +
    finishCost (Fintype.card V) (Fintype.card ↥(live G.cap)) G.autoBits R

/-- The program returned the address of these partition rows. A client
can state its own property of the very list stored at that address. -/
def ReturnsRows (G : Network V E) (y : Exit 25) (P : List (V → V) → Prop) :=
  y.1 = .inl G.hierarchyBase ∧ ∃ ps : List (V → V),
    GenericRAM.OutputsSlice y.2.mem G.hierarchyBase (ps.flatMap (Refinement.row (Fintype.equivFin V))) ∧
    ps.length = G.autoBits+1 ∧ P ps

def ApproxOutput (G : Network V E) (y : Exit 25) :=
  let b := G.autoBits
  let k := qualityBound b (confidence b b)
  G.ReturnsRows y fun ps =>
    memberships Finset.univ ps = (b+1)*Fintype.card V ∧
    G.Approximates ps k ∧ k ≤ 2^56*(b:ℝ)^7 ∧ G.Evaluates ps k (fairWidth b)

section
variable {y : Exit 25}

omit [DecidableEq E] in
/-- Read the returned partition rows and their guarantee for the same partition list. -/
theorem ApproxOutput.rows (h : G.ApproxOutput y) :
    y.1 = .inl G.hierarchyBase ∧ ∃ ps : List (V → V),
      GenericRAM.OutputsSlice y.2.mem G.hierarchyBase
        (ps.flatMap (Refinement.row (Fintype.equivFin V))) ∧
      ps.length = G.autoBits+1 ∧
      G.Approximates ps (qualityBound G.autoBits (confidence G.autoBits G.autoBits)) := by
  obtain ⟨base,ps,rows,len,_,approx,_⟩ := h
  exact ⟨base,ps,rows,len,approx⟩

omit [DecidableEq E] in
/-- Choose a continuation after seeing the partitions. The last implication
retains the link to this exit without exposing addresses to the client. -/
theorem ApproxOutput.withRows (h : G.ApproxOutput y) :
    ∃ ps : List (V → V), ps.length = G.autoBits+1 ∧
      G.Approximates ps (qualityBound G.autoBits (confidence G.autoBits G.autoBits)) ∧
      ∀ {P : List (V → V) → Prop}, P ps → G.ReturnsRows y P := by
  obtain ⟨base,ps,rows,len,approx⟩ := h.rows
  exact ⟨ps,len,approx,fun {_} claim => ⟨base,ps,rows,len,claim⟩⟩

omit [DecidableEq V] [DecidableEq E] in
/-- The hierarchy starts at least two cells beyond the encoded matrix width. -/
theorem before_hierarchy (H : Network V E) :
    MatrixAlgorithms.COO.width (Fintype.card E) + 2 ≤ H.hierarchyBase := by
  unfold hierarchyBase Traversal.rowsAt Incidences.limit Traversal.directory tableStart signBase
  omega

end

theorem StoredApproximator.output {s t : Data 25} {tape : G.Sample}
    (h : G.StoredApproximator H endAt s t tape) (base : t.regs 6 = .inl G.hierarchyBase) :
    G.ApproxOutput (t.regs 6,t) :=
  ⟨base,G.refined tape,h.rows,G.refined_length tape,h.quality⟩

def RunUsing (G : Network V E) (code : Builder) (R w : ℕ)
    (width : inputWidth G.autoBits (Fintype.card V) (Fintype.card E) ≤ w) :=
    let src := signSource w ((inputSource G.autoBits (Fintype.card V) (Fintype.card E)).fits.trans_le
      (Nat.pow_le_pow_right (by decide) width))
    let prog := programUsing code
    let x := (0,start25 G.rawCells)
    let time := G.approxTime R
    let z := Online.run (step src prog) time x
    GenericRAM.Algebraic.InputFits w G.rawCells ∧
    Workspace src prog x time (time+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount G.autoBits (Fintype.card V) ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (G.ApproxOutput y))) ≤ 1/2^G.autoBits

def ApproxRun (G : Network V E) (game : MatrixAlgorithms.Block) (R w : ℕ)
    (width : inputWidth G.autoBits (Fintype.card V) (Fintype.card E) ≤ w) :=
  G.RunUsing (fromGraph game) R w width

theorem online_using {code : Builder}
    (width : inputWidth B N (Fintype.card E) ≤ w)
    (fit : (withSigns (finishUsing code)).size < 2^w)
    (mask : BuildRows G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt code)
    (limit : finishLimit G.hierarchyBase N B ≤ endAt) (room : endAt < 2^w) :
    G.RunUsing code R w width := by
  apply fromRaw (H := R) (T := finishCost N (Fintype.card ↥(live G.cap)) B R)
    (finishUsing code) 6 G.ApproxOutput width fit
  intro z y h state
  obtain ⟨u,run,base,tape,stored⟩ := h.approximatorUsing state mask limit room
  refine ⟨u,run,?_,stored.output base⟩
  rw [base]
  have le := (max_le_iff.mp limit).2
  exact decide_eq_true (by omega : G.hierarchyBase < 2^w)

theorem online_approximator {game : MatrixAlgorithms.Block}
    (width : inputWidth B N (Fintype.card E) ≤ w)
    (fit : (withSigns (finishApprox game)).size < 2^w)
    (mask : LocalMask G.solverGraph G.solverOrder B Q (directory Q B N) w R endAt game)
    (limit : finishLimit G.hierarchyBase N B ≤ endAt) (room : endAt < 2^w) :
    G.ApproxRun game R w width :=
  online_using width fit (mask.buildRows (max_le_iff.mp limit).1 room) limit room

end GraphAlgorithms.Congestion.Network
