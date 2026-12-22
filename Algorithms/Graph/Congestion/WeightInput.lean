import Algorithms.Graph.Congestion.MeasureRegion
import Algorithms.Matrix.Indexed.SparseCopy
import Algorithms.Graph.Congestion.Refinement

/-! The first three words contain the vertex count and the bases of
the adjacency directory and the reusable label table. The previous
partition row is two rows below the stack. At the first level it
is the identity row. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] {G : Network V E} {n w a p r j m : ℕ}
    {s t : D} {e : V ≃ Fin n} {q : Buckets V (E ⊕ E)} {P : V → V}

structure WeightInput (G : Network V E) (e : V ≃ Fin n) (q : Buckets V (E ⊕ E))
    (a p w : ℕ) (s : D) : Prop where
  ncell : s.mem 0 = .inl n
  dir : s.mem 1 = .inl a
  dest : s.mem 2 = .inl p
  lower : 3 ≤ p
  addr : a ≤ p
  blank : ∀ v, s.mem (p+(e v).val) = .inl n
  edges : ∃ lo hi slot next, hi ≤ p ∧ BucketTable.Space w lo hi (fun v => a+(e v).val) slot ∧
    BucketTable.Holds s (fun v => a+(e v).val) slot (fun i => (e (G.neighbor i)).val)
      G.capacityAt q next

omit [DecidableEq V] in
theorem WeightInput.keep (h : WeightInput G e q a p w s)
    (fr : ∀ i, i < p+n → t.mem i = s.mem i) : WeightInput G e q a p w t := by
  have le := h.lower
  obtain ⟨lo,hi,slot,next,lim,space,table⟩ := h.edges
  exact ⟨(fr 0 (by omega)).trans h.ncell,(fr 1 (by omega)).trans h.dir,
    (fr 2 (by omega)).trans h.dest,le,h.addr,fun v => (fr _ (by omega)).trans (h.blank v),
    lo,hi,slot,next,lim,space,table.keep space (fun i _ high => fr i (by omega))⟩

def loadWeight : Block :=
  .seq (.op (.load 22 0)) <| .seq (.op (.load 9 1)) <| .seq (.op (.const 5 (.word 2))) <|
  .seq (.op (.load 5 5)) <| .seq (.op (.alu .wordSub 6 ![16,22])) <|
  .seq (.op (.alu .wordSub 6 ![6,22])) <| .seq (.op (.copy 3 14)) (.op (.alu .wordAdd 7 ![14,2]))

omit [DecidableEq V] in
theorem WeightInput.load (h : WeightInput G e q a p w s) (zero : s.regs 0 = .inl 0)
    (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl m) (sep : p+n ≤ r)
    (gap : r+n+n ≤ j) (fit : j+m < 2^w) :
    ∃ t, Exec w loadWeight s t 8 ∧ t.mem = s.mem ∧ t.regs 3 = .inl j ∧ t.regs 7 = .inl (j+m) ∧
      t.regs 5 = .inl p ∧ t.regs 6 = .inl r ∧ t.regs 9 = .inl a := by
  have low := h.lower
  have addr := h.addr
  refine ⟨_,thenDo 7 (exec_read zero h.ncell (by omega) (by simp [admissible]; omega)) <|
    thenDo 6 (exec_read (a := 1) (v := .inl a) (by exact one) (by exact h.dir)
      (by omega) (by simp [admissible]; omega)) <|
    thenDo 5 (exec_word (n := 2) (by omega)) <|
    thenDo 4 (exec_read (a := 2) (v := .inl p) rfl (by exact h.dest) (by omega)
      (by simp [admissible]; omega)) <|
    thenDo 3 (exec_wordSub (i := r+n+n) (j := n) (by exact base) rfl (by omega) (by omega)) <|
    thenDo 2 (exec_wordSub (i := r+n) (j := n) (by exact congrArg Sum.inl (Nat.add_sub_cancel _ _))
      rfl (by omega) (by omega)) <|
    thenDo 1 (exec_copy (n := j) (by exact cur) (by omega)) <|
    exec_wordAdd (u := j) (v := m) (by exact cur) (by exact len) fit,
    rfl,rfl,rfl,rfl,congrArg Sum.inl (Nat.add_sub_cancel _ _),rfl⟩

omit [DecidableEq V] in
theorem row_column (row : OutputsSlice s.mem r (Refinement.row e P)) (v : V) :
    s.mem (r+(e v).val) = .inl (e (P v)).val := by
  simpa [labels] using (Refinement.row_at e).mp row (e v)

end GraphAlgorithms.Congestion.Network.Traversal
