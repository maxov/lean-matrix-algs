import Algorithms.Graph.Congestion.DecideRegion
import Algorithms.Graph.Congestion.Theory.Adjacency
import Algorithms.Matrix.Indexed.SumRows

/-! Measure the active region in its original vertex order. For an
active vertex, comparing against a missing owner always crosses the
boundary, even if both endpoints had the same label before restriction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed.Boundary RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p j b k : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {A : Finset V} {P : V → V}

def restricted (e : V ≃ Fin n) (P : V → V) (A : Finset V) (v : V) :=
  if v ∈ A then some (e (P v)) else none

omit [Fintype V] in
theorem row_weight (adj : G.Adjacency q) {v : V} (hv : v ∈ A) :
    rowCharge q G.neighbor G.capacityAt (restricted e P A) v = G.rootWeight P A v := by
  rw [← adj.root P hv,rowCharge]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : G.neighbor i ∈ A <;> simp [crossing,restricted,hv,h]

theorem rows_weight (adj : G.Adjacency q) :
    ((vertexOrder A).map (rowCharge q G.neighbor G.capacityAt (restricted e P A))).sum = G.weight P A := by
  rw [((vertexOrder_perm A).map _).sum_eq,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  exact sum_congr rfl (fun v hv => row_weight adj hv)

theorem rows_cost_le (adj : G.Adjacency q) (A : Finset V) {k rate : ℕ} (le : k ≤ rate) :
    ((vertexOrder A).map (fun x => (q x).length*rate+k)).sum ≤ G.regionSize A*rate := by
  rw [((vertexOrder_perm A).map _).sum_eq,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,
    regionSize,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← adj.count,add_mul,one_mul,add_comm rate]
  exact Nat.add_le_add_left le _

theorem rows_cost (adj : G.Adjacency q) (A : Finset V) :
    ((vertexOrder A).map (fun x => (q x).length*13+10)).sum ≤ G.regionSize A*13 :=
  rows_cost_le adj A (by decide : 10 ≤ 13)

def measure : Block :=
  .seq (.op (.copy 3 14)) <| .seq (.op (.alu .wordAdd 7 ![14,2])) <|
  .seq (.op (.const 8 (.rational 0))) <| .seq (.op (.const 11 (.rational 0))) sumRows

theorem measure_spec (adj : G.Adjacency q)
    (tables : MatrixAlgorithms.Indexed.Boundary.Sources e (restricted e P A) a p q G.neighbor G.capacityAt w s) (room : p+n < 2^w)
    (cur : s.regs 14 = .inl j) (length : s.regs 2 = .inl A.card)
    (endAt : j+A.card < 2^w) (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w measure s t (G.regionSize A*13+6) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (G.weight P A) ∧ t.regs 11 = .inr 0 ∧ t.regs 7 = .inl (j+A.card) := by
  have move := exec_copy (dst := 3) cur (by omega : j < 2^w)
  have add := exec_wordAdd (x := s.set 3 (.inl j)) (dst := 7) (a := 14) (b := 2) (u := j)
    (v := A.card) cur length endAt
  let u := (s.set 3 (.inl j)).set 7 (.inl (j+A.card))
  let d := (u.set 8 (.inr 0)).set 11 (.inr 0)
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have loaded : MatrixAlgorithms.Indexed.Boundary.Sources e (restricted e P A) a p q G.neighbor G.capacityAt w d :=
    tables.keep rfl rfl rfl rfl rfl
  obtain ⟨t,run,mem,out⟩ := loaded.sumRows room.le (by omega) (vertexOrder A) src rfl
    (by rw [len]; rfl) rfl (by rw [len]; exact endAt)
  rw [rows_weight adj] at out
  have cost := rows_cost adj A
  refine ⟨t,?_,mem,out,(Frame.saved run 11 (by decide)).trans rfl,
    (Frame.saved run 7 (by decide)).trans rfl⟩
  have zero := exec_zero (s := u) (dst := 8) (w := w)
  have flag := exec_zero (s := u.set 8 (.inr 0)) (dst := 11) (w := w)
  exact (move.within.seq (add.within.seq (zero.within.seq (flag.within.seq run)))).mono (by omega)

end GraphAlgorithms.Congestion.Network.Traversal
