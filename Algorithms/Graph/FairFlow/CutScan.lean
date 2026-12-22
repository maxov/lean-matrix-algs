import Algorithms.Graph.FairFlow.AdvanceCut

/-! Build the capacity table for all partition rows. Only the
output range and two temporary vectors may change. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {ps : List (V → V)}

def capacityRow (G : Network V E) (P : V → V) := (pruneBatch G P).caps

theorem capacity_length (G : Network V E) (P : V → V) :
    (capacityRow G P).length = N := List.length_ofFn

def cutScan : Block := .loop (belowLength 17 19) advanceCut

theorem CutInput.scan (h : CutInput G q w a p j s) (adj : G.Adjacency q)
    (pos : 0 < N) (ptr : s.regs 17 = .inl r) (out : s.regs 18 = .inl c)
    (stop : s.regs 19 = .inl (r+ps.length*N)) (sep : p+N ≤ r)
    (low : r+ps.length*N ≤ c) (high : c+ps.length*N ≤ j) (room : j+N+N+N < 2^w)
    (data : OutputsSlice s.mem r (ps.flatMap (Refinement.row enumV))) :
    ∃ t, ExecWithin w cutScan s t (ps.length*(29*G.regionSize univ+24*N+43)+2) ∧
      OutputsSlice t.mem c (ps.flatMap (capacityRow G)) ∧
      (∀ i, i < c ∨ c+ps.length*N ≤ i → i < j+N ∨ j+N+N+N ≤ i → t.mem i = s.mem i) := by
  have read := Algebraic.Record.cells_length (Refinement.row enumV)
    (Refinement.row_length enumV) ps
  have write := Algebraic.Record.cells_length (capacityRow G) (capacity_length G) ps
  obtain ⟨t,go,_,_,_,_,out,rest⟩ := Algebraic.Record.transformFrame_spec
    (body := advanceCut) (src := 17) (last := 19) (dst := 18)
    (fun _ => 29*G.regionSize univ+24*N+41) (Refinement.row enumV) (capacityRow G)
    (fun P => by rw [Refinement.row_length]; exact pos) (CutInput G q w a p j)
    (fun i => i < j+N ∨ j+N+N+N ≤ i)
    (fun i _ hi => by omega) (fun i _ hi => by rw [write] at hi; omega) (by
      intro P _ u v d input cur fin dst lo lim bound endAt _ row
      rw [Refinement.row_length] at bound ⊢
      rw [capacity_length,write] at endAt
      rw [capacity_length]
      obtain ⟨t,run,inv,next,done,col,fr⟩ := input.advance adj cur dst
        (by omega) (by omega) (by omega) room row
      exact ⟨t,run,inv,next,(Frame.saved run 19 (by decide)).trans fin,done,col,
        fun i hi hj => fr i hj hi⟩)
    (by omega) (by rw [write]; omega) (by rw [read]) (.inl low) h ptr stop out data
  rw [Algebraic.Record.sum_fixed] at go
  rw [write] at rest
  exact ⟨t,go,out,fun i hi hj => rest i hj hi⟩

end GraphAlgorithms.Congestion.Network.Traversal
