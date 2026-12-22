import Algorithms.Graph.FairFlow.OpenCuts
import Algorithms.Graph.FairFlow.RunPrune

/-! Turn the result of suffix refinement into both shared inputs for
the pruning loop, without modifying the hierarchy or adjacency lists. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {ps : List (V → V)}

def fillCuts : Block := .seq startCuts cutScan

def cutLimit (r k n : ℕ) := r+k*n+k*n+n+n+n

def cutTime (n m k : ℕ) := n*6+9+(k*(29*(n+2*m)+24*n+43)+2)

theorem WeightInput.fillCuts (h : WeightInput G enumV q a p w s) (adj : G.Adjacency q)
    (head : Refinement.Head N (r+(ps.length+1)*N) w 0 r s)
    (pos : 0 < N) (sep : p+N ≤ r) (room : cutLimit r (ps.length+1) N < 2^w)
    (rows : OutputsSlice s.mem r ((concreteLevels enumV id ps).flatMap (Refinement.row enumV))) :
    ∃ t, ExecWithin w Traversal.fillCuts s t (cutTime N (Fintype.card E) (ps.length+1)) ∧
      TestTables G ps r w t.mem ∧
      (∀ i, i < r ∨ cutLimit r (ps.length+1) N ≤ i → t.mem i = s.mem i) := by
  let ls := concreteLevels enumV id ps
  have size : ls.length = ps.length+1 :=
    (concreteLevels_same enumV id ps).length_eq.symm.trans (levels_length id ps)
  let k := ps.length+1
  unfold cutLimit at room
  obtain ⟨d,go,input,ptr,dst,stop,fr⟩ := h.startCuts head sep (by omega)
  have len : (ls.flatMap (Refinement.row enumV)).length = k*N :=
    (Algebraic.Record.cells_length _ (Refinement.row_length enumV) ls).trans
      (congrArg (·*N) size)
  have labels : OutputsSlice d.mem r (ls.flatMap (Refinement.row enumV)) :=
    Algebraic.Record.keepSlice rows (fun i _ hi => fr i (by rw [len] at hi; unfold k at hi; omega))
  obtain ⟨t,run,values,rest⟩ := input.scan adj pos ptr dst (by rw [size]; exact stop)
    sep (by rw [size]) (by rw [size]) room labels
  rw [size,show G.regionSize univ = N+2*Fintype.card E from G.records_total] at run
  rw [size] at rest
  refine ⟨t,go.seq run,⟨by omega,?_,?_⟩,fun i hi =>
    (rest i (by unfold cutLimit at hi; omega) (by unfold cutLimit at hi; omega)).trans
      (fr i (by unfold cutLimit at hi; omega))⟩
  · rw [tests,List.flatMap_map]
    change OutputsSlice t.mem r (ls.flatMap (Refinement.row enumV))
    apply Algebraic.Record.keepSlice labels
    intro i _ hi
    rw [len] at hi
    unfold k at hi
    exact rest i (by omega) (by omega)
  rw [tests,List.flatMap_map]
  exact values

end GraphAlgorithms.Congestion.Network.Traversal
