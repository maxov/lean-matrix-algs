import Algorithms.Graph.FairFlow.ArcPage

/-! Measure and format the local graph, then restore the four
registers used by the owner scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

structure StreamInput (s : D) (p q r a n e k l : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  endAt : s.regs 4 = .inl (p+3*e)
  stride : s.regs 12 = .inl l
  indices : s.regs 13 = .inl q
  keys : s.regs 14 = .inl r
  scratch : s.regs 15 = .inl a
  levels : s.regs 18 = .inl (k+1)
  base : s.regs 19 = .inl p
  count : s.regs 21 = .inl n

def restoreInputs : Block :=
  .seq (.op (.copy 2 21)) <| .seq (.op (.copy 5 13)) <|
    .seq (.op (.copy 6 14)) (.op (.copy 7 15))

def arrange : Block := .seq arcPage (.seq COO.Stream.fromRecords restoreInputs)

theorem arrange_spec (h : StreamInput s p q r a U.card m ps.length N)
    (input : OutputsSlice s.mem p (arcRecords G U c))
    (lo : q+U.card ≤ p) (space : p+Segment.space size ≤ a) (hi : a+N ≤ r) (fit : r < 2^w) :
    ∃ t, ExecWithin w arrange s t (21*m+45) ∧ Sources t p q r a U.card m ps.length N ∧
      t.regs 19 = .inl p ∧ t.regs 20 = .inl m ∧ t.regs 21 = .inl U.card ∧
      OutputsSlice t.mem (Segment.page p size 2) (arcCells G U c) ∧
      ∀ j, j < p ∨ a ≤ j → t.mem j = s.mem j := by
  have wide : p+Segment.space size ≤ 2^w := by omega
  obtain ⟨d,init,b,src,dst,raw,owners,count,mem⟩ :=
    arcPage_spec h.one h.count h.levels h.base h.endAt wide
  obtain ⟨u,go,graph,rest⟩ := packArcs (ps := ps) (nn := nn) (s := d)
    (by rw [mem]; exact input) b src dst wide
  have keep := Frame.saved (init.within.seq go)
  have num := (keep 21 rfl).trans h.count
  have ids := (keep 13 rfl).trans h.indices
  have keys := (keep 14 rfl).trans h.keys
  have temp := (keep 15 rfl).trans h.scratch
  let t := (((u.set 2 (.inl U.card)).set 5 (.inl q)).set 6 (.inl r)).set 7 (.inl a)
  have back : Exec w restoreInputs u t 4 := by
    unfold restoreInputs
    exact thenDo 3 (exec_copy num (by omega : U.card < 2^w)) <|
      thenDo 2 (exec_copy (n := q) (by exact ids) (by omega)) <|
      thenDo 1 (exec_copy (n := r) (by exact keys) fit)
        (exec_copy (n := a) (by exact temp) (by omega))
  have fixed := Frame.saved go
  refine ⟨t,(init.within.seq (go.seq back.within)).mono (by omega),
    ⟨⟨(keep 1 rfl).trans h.one,rfl⟩,(keep 0 rfl).trans h.zero,rfl,rfl,rfl,
      (keep 12 rfl).trans h.stride,(fixed 16 rfl).trans raw,(fixed 17 rfl).trans owners,
      (keep 18 rfl).trans h.levels⟩,(keep 19 rfl).trans h.base,(fixed 20 rfl).trans count,
    num,graph,?_⟩
  intro j hj
  have bound := Segment.fit size
  have edge := (pitch_bounds U.card m ps.length).2.2
  rw [Segment.space] at space
  have page : Segment.page p size 2 = p+152+2*size := by
    norm_num [Segment.page,base,← Nat.add_assoc]
  exact (rest j (by omega)).trans (congrFun mem j)

end GraphAlgorithms.Congestion.Network.Regional
