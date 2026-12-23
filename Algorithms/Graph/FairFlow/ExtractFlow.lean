import Algorithms.Graph.FairFlow.ScanMatch
import Algorithms.Graph.FairFlow.SolveMatch

/-! The validated matching call supplies everything needed by the
three scans. Spokes follow the ordinary flow and are ignored. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w p q a n m k j z h b o : ℕ} {s : D} {A : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
local notation "count" => List.length (ordinaryKeys G A)
local notation "pairs" => List.flatMap (recordCells A) (ordinary G A)
open Workspace
variable [DecidableEq E] {ps : List (V → V)} {W L : Finset V} {dst : ℕ}
    {S : Finset (V ⊕ Option Bool)} {y : E ⊕ Option Bool × V → ℝ}
local notation "M" => Fintype.card E
local notation "P" => last id ps
local notation "ε" => tolerance (gameRounds b (confidence b b))
local notation "φ" => conductance b
local notation "c" => G.gameSpokes P A W L ε φ
local notation "side" => k+A.card+roundRegs.length
local notation "L₀" => initialLayout V E
local notation "W₀" => Extractor.width V E
variable {nn : ∀ (i : Option Bool) (v : V), v ∈ A →
    0 ≤ G.gameSpokes (last id ps) A W L (tolerance (gameRounds b (confidence b b)))
      (conductance b) i v}
local notation "size" => rowPitch A.card (arcCount G A c nn) ps.length

def extractFlow (V E : Type) [Fintype V] [Fintype E] (b p o q dst : ℕ) : Block :=
  .seq (scanMatch V E p o (1/(12*roundConductance b))) (finishForest V E o q dst)

private theorem FlowAt.ordinaryPrefix {cap : Option Bool → V → ℝ}
    {nonneg : ∀ i v, v ∈ A → 0 ≤ cap i v} {levels : ℕ} {mem : ℕ → Cell}
    (flow : FlowAt G A cap nonneg y p (rowPitch A.card (arcCount G A cap nonneg) levels) mem) :
    let stride := rowPitch A.card (arcCount G A cap nonneg) levels
    count ≤ stride ∧ OutputsSlice mem (Segment.page p stride 19)
      ((ordinaryKeys G A).map (fun e => .inr (y (.inl e)))) := by
  have len := arc_length (G := G) nonneg
  rw [List.length_append,ordinary,List.length_map] at len
  rw [FlowAt,edge_keys,List.map_append,List.map_map] at flow
  exact ⟨by have := (pitch_bounds A.card (arcCount G A cap nonneg) levels).2.2; omega,
    (splitCells flow).1⟩

theorem ProposalStart.extract (start : ProposalStart s a pool A.card N j side (z+N) ps.length)
    (weights : IndexedWeights G ord a w s)
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (g : G.Input b) (sub : W ⊆ A) (pos : 1 ≤ G.regionSize A)
    (fair : (G.attach A c nn).Fair (.inr source) (.inr sink) (1+ε) S y)
    (stride : s.regs 6 = .inl size) (depth : ps.length+1 < 2^w)
    (gap : pool+N ≤ j) (lo : j+A.card ≤ z+N)
    (early : z+N+A.card ≤ k) (low : side+A.card ≤ dst)
    (limit : p+3+Segment.space size ≤ o)
    (out : dst+3*(N+2*M)+3 ≤ o) (below : dst ≤ p)
    (sep : o+forestSpace V E b ≤ q) (room : q+(L₀).scratch < 2^w)
    (active : OutputsSlice s.mem z (flags A W)) (weight : OutputsSlice s.mem k (charges G P A))
    (split : OutputsSlice s.mem side (flags A L))
    (cut : OutputsSlice s.mem (z+N) (flags A (leaves S)))
    (flow : FlowAt G A c nn y (p+3) size s.mem)
    (empty : Reserved G q w s.mem) :
    ∃ t, ExecWithin w (extractFlow V E b p o q dst) s t
        ((90*G.regionSize A+81)+(73+useRate b*G.regionSize A)) ∧
      OutputsSlice t.mem dst (localCells A (transfersIn G P A W L φ S y)) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      ∀ i, i < dst ∨ o+forestSpace V E b ≤ i → t.mem i = s.mem i := by
  obtain ⟨bound,signed⟩ := flow.ordinaryPrefix
  have r : o+65+2^W₀ ≤ o+forestSpace V E b := by unfold forestSpace; omega
  obtain ⟨he,small⟩ := game_accuracy g.pos (confidence b b)
  have hp := (parameters g.pos (confidence b b)).1
  obtain ⟨_,_,_,bounded⟩ := fair.game_supply he.le small hp sub
  have scale : ((1/(12*roundConductance b) : ℚ) : ℝ) = 1/(12*φ) := by
    push_cast
    rw [roundConductance_eq]
  have mass : OutputsSlice s.mem k (Traversal.column A (G.rootWeight P A)) := by
    rw [Traversal.column_eq]; exact weight
  obtain ⟨v,read,records,nil,one,addr,rest⟩ := start.scan
    (C := leaves S) (y := fun e => y (.inl e)) (u := 1/(12*φ)) (o := o)
    weights parent stride depth gap lo early (by omega) bound limit (by omega)
    sub bounded.live_subset active mass split cut signed scale
  have saved := (reserveForest_spec (G := G) room).stable _ v.mem empty
    (fun i hi => rest i (by omega))
  obtain ⟨t,run,data,reg,keep⟩ := finishForest_spec fair g he.le small hp sub pos
    nil one saved records sep room out
  refine ⟨t,read.seq run,data,?_,fun i hi => (keep i hi).trans (rest i (by omega))⟩
  intro i hi
  apply (reg i hi).trans
  simp at hi
  rcases hi with rfl|rfl|rfl
  · exact nil.trans start.zero.symm
  · exact one.trans start.one.symm
  exact addr.trans start.cap.symm

end GraphAlgorithms.Congestion.Network.Regional
