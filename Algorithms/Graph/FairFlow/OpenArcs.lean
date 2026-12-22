import Algorithms.Graph.FairFlow.NumberSelected
import Algorithms.Graph.FairFlow.EmitRow
import Algorithms.Graph.Congestion.InitWeight

/-! Reuse the sentinel column immediately above the incidence pool
as the local address table of this call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
variable {trim : Bool}
variable [Fintype E] {k : ℕ}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)

structure ArcInput (s : D) (q a k p n rows : ℕ) : Prop where
  nil : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  parent : s.regs 2 = .inl rows
  base : s.regs 5 = .inl q
  dir : s.regs 9 = .inl a
  size : s.regs 12 = .inl n
  keys : s.regs 13 = .inl k
  dest : s.regs 19 = .inl p

def enterEdges : Block :=
  .seq (.op (.copy 21 6)) <| .seq (.op (.copy 23 2)) <| .seq (.op (.copy 3 13)) <|
  .seq (.op (.copy 4 19)) <| .seq (.op (.const 6 (.word 2))) <|
  .seq (.op (.alu .wordAdd 16 ![9,12])) (.op (.const 11 (.rational 0)))

def openArcs : Block := .seq numberSelected enterEdges

theorem ArcInput.openArcs_spec {rows : ℕ} (h : ArcInput s pool a k p N rows)
    (edges : IndexedWeights G ord a w s) (num : s.regs 20 = .inl U.card)
    (keys : OutputsSlice s.mem k (Network.vertices enumV U))
    (wide : 2 < 2^w) (small : rows ≤ N) (gap : pool+N ≤ k)
    (sep : k+U.card ≤ p) (fit : p < 2^w) :
    ∃ t, ExecWithin w openArcs s t (U.card*8+12) ∧ EdgeInput G ord U a pool t ∧
      t.regs 3 = .inl k ∧ t.regs 7 = .inl (k+U.card) ∧ t.regs 4 = .inl p ∧
      t.regs 23 = .inl rows ∧ t.regs 21 = .inl U.card ∧
      ∀ i, i ∉ SparseCopy.targets enumV pool (vertexOrder U) → t.mem i = s.mem i := by
  obtain ⟨u,go,count,stop,table,fr⟩ := numberSelected_spec h.nil h.one h.base h.keys num gap
    (sep.trans_lt fit) edges.blank keys
  have keep := Frame.saved go
  have le : a+N ≤ pool := by unfold Incidences.limit; omega
  let d := ((((((u.set 21 (.inl U.card)).set 23 (.inl rows)).set 3 (.inl k)).set 4
    (.inl p)).set 6 (.inl 2)).set 16 (.inl (a+N))).set 11 (.inr 0)
  have start : Exec w enterEdges u d 7 := by
    unfold enterEdges
    exact thenDo 6 (exec_copy count (by omega)) <|
      thenDo 5 (exec_copy (n := rows) (by exact (keep 2 rfl).trans h.parent) (by omega)) <|
      thenDo 4 (exec_copy (n := k) (by exact (keep 13 rfl).trans h.keys) (by omega)) <|
      thenDo 3 (exec_copy (n := p) (by exact (keep 19 rfl).trans h.dest) fit) <|
      thenDo 2 (exec_word wide) <|
      thenDo 1 (exec_wordAdd (u := a) (v := N) (by exact (keep 9 rfl).trans h.dir)
        (by exact (keep 12 rfl).trans h.size) (by omega)) exec_zero
  have run := go.seq start.within
  have reg := Frame.saved run
  refine ⟨d,run.mono (by omega),⟨⟨(reg 1 rfl).trans h.one,(reg 5 rfl).trans h.base,rfl,
    (reg 12 rfl).trans h.size,table⟩,(reg 0 rfl).trans h.nil,rfl,(reg 9 rfl).trans h.dir,
    rfl,BucketTable.Holds.keep edges.stored (Incidences.space enumV ord edges.fit) ?_⟩,
    rfl,stop,rfl,rfl,rfl,fr⟩
  exact fun i _ hi => fr i (fun mem => (SparseCopy.targets_bounds mem).1.not_gt hi)

end GraphAlgorithms.Congestion.Network.Regional
