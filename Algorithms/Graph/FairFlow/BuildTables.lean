import Algorithms.Graph.FairFlow.FillCuts
import Algorithms.Graph.FairFlow.CopyTests
import Algorithms.Graph.FairFlow.LocateLevel

/-! Build both pruning tables from the current hierarchy prefix. Only
vertices and completed partitions enter the refinement, and the original
rows stay available for the next hierarchy level. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {ps : List (V → V)} {b : ℕ}

def testLimit (r k n : ℕ) := max (r+k*n+n*n) (cutLimit r k n)

def testTime (n m i : ℕ) :=
  9+((i+1)*n*7+9+(3+(i*(n*24+12)+2+cutTime n m (i+1))))

def buildTables (r : ℕ) : Block :=
  .seq locateLevel <| .seq (copyTests r) <| .seq Refinement.position <|
  .seq Refinement.scan fillCuts

theorem WeightInput.buildTables (h : WeightInput G enumV q a p w s) (adj : G.Adjacency q)
    (head : Header (layout N b (p+N+N) ps.length) s)
    (pos : 0 < N) (low : 3 ≤ a) (space : p+N+N+ps.length*N+N ≤ r)
    (room : testLimit r (ps.length+1) N < 2^w)
    (data : OutputsSlice s.mem (p+N) ((id::ps).flatMap (Refinement.row enumV))) :
    ∃ t, ExecWithin w (Traversal.buildTables r) s t (testTime N (Fintype.card E) ps.length) ∧
      TestTables G ps r w t.mem ∧
      (∀ i, i < r ∨ testLimit r (ps.length+1) N ≤ i → t.mem i = s.mem i) := by
  have len : r+ps.length*N+N = r+(ps.length+1)*N := by rw [Nat.succ_mul,Nat.add_assoc]
  have scan := (le_max_left ..).trans_lt room
  have cuts := (le_max_right ..).trans_lt room
  have count := Nat.le_mul_of_pos_right (ps.length+1) pos
  have base := h.lower
  have k : ps.length+1 < 2^w := by omega
  obtain ⟨d,start,n,loc,levels,_,mem⟩ := locateLevel_spec (i := ps.length)
    head.zero head.one h.ncell h.dir h.dest head.base pos low h.addr (by omega : _ < 2^w)
  have saved := Frame.saved start.within
  obtain ⟨u,copy,header,zero,num,ptr,rows,fr⟩ := copyTests_spec
    ((saved 0 (by decide)).trans head.zero) ((saved 1 (by decide)).trans head.one) n loc levels
    ((congrFun mem _).trans h.ncell) k (by rw [Nat.succ_mul]; omega)
    (by omega : r+(ps.length+1)*N < 2^w) (by omega) (by rw [mem]; exact data)
  obtain ⟨v,move,here,same⟩ := Refinement.position_spec header zero num ptr (by omega : ps.length < 2^w)
    (by omega)
  rw [len] at here
  obtain ⟨z,refineRows,done,refined,safe⟩ := Refinement.scan_frame enumV
    (by omega : N < 2^w) scan id ps here len.le (by rw [same]; exact rows)
  have preserved (i) (hi : i < r ∨ r+(ps.length+1)*N+N*N ≤ i) : z.mem i = s.mem i :=
    (safe i (by omega) (by omega)).trans ((congrFun same i).trans
      ((fr i (by omega)).trans (congrFun mem _)))
  have input := h.keep (t := z) (fun i hi => preserved i (by omega))
  obtain ⟨t,run,tables,rest⟩ := input.fillCuts adj done pos (by omega) cuts refined
  refine ⟨t,start.within.seq (copy.seq (move.within.seq (refineRows.seq run))),tables,?_⟩
  intro i hi
  simp only [testLimit,max_le_iff] at hi
  exact (rest i (by omega)).trans (preserved i (by omega))

end GraphAlgorithms.Congestion.Network.Traversal
