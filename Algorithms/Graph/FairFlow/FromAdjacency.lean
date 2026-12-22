import Algorithms.Graph.FairFlow.GenerateArcs
import Algorithms.Graph.FairFlow.FromStream

/-! Generate and solve a compact regional instance. Reserve the
last global row before the partition tables for owner scratch.
All memory below the solver base is restored. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
variable {trim : Bool}
variable [Fintype E] {k : ℕ}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
open Workspace
variable [DecidableEq E] {r b : ℕ} {ps : List (V → V)} {factor : ℚ}
    {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length
local notation "answer" => candidate G b ps U c nn

def positionTables (r : ℕ) : Block :=
  .seq (.op (.const 14 (.word r))) (.op (.alu .wordSub 15 ![14,12]))

def fromAdjacency (trim : Bool) (r b : ℕ) (factor : ℚ) : Block :=
  .seq (generateArcs trim) (.seq (positionTables r) (fromStream b factor))

def proposalTime (G : Network V E) (A U : Finset V) (k arcs : ℕ) :=
  generateTime G A U+21*arcs+48+ownerTime U.card k+setupTime U.card k

theorem ArcInput.proposal (h : ArcInput s pool a k p N A.card) (sub : U ⊆ A)
    (weights : IndexedWeights G ord a w s) (num : s.regs 20 = .inl U.card)
    (keys : s.regs 14 = .inl j) (first : s.regs 15 = .inl z)
    (levels : s.regs 18 = .inl (ps.length+1))
    (selected : OutputsSlice s.mem k (Network.vertices enumV U))
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (spokes : SpokesOn A U c (positions trim z A.card) s.mem)
    (data : TestTables G ps r w s.mem)
    (pos : 0 < b) (depth : ps.length ≤ b) (nonempty : 0 < N)
    (ok : G.ComputedCall factor b ps U c nn)
    (gap : pool+N ≤ k) (sep : k+U.card ≤ p)
    (below : pool+N ≤ j) (src : j+A.card ≤ p) (pad : pool+N ≤ z) (cols : z+3*A.card ≤ p)
    (space : p+Segment.space size+N ≤ r) :
    ∃ t, ExecWithin w (fromAdjacency trim r b factor) s t
        (proposalTime G A U ps.length m+10*G.scheduledFee b ps U c factor) ∧
      t.mem (p+24+59) = .inr 1 ∧
      OutputsSlice t.mem (Segment.page p size 17) (flags U (leaves answer.1)) ∧
      OutputsSlice t.mem (Segment.page p size 19)
        ((edges G ord (regionOrder U) c nn).map (fun i => .inr (answer.2 i))) ∧
      (∀ x, x < p ∨ r ≤ x → t.mem x = s.mem x) ∧
      t.regs 19 = .inl p ∧ t.regs 1 = .inl 1 ∧ t.regs 21 = .inl U.card ∧
      t.regs 20 = .inl m ∧ t.regs 6 = .inl size := by
  have fit := data.fit
  have bound := Segment.fit size
  have edge := (pitch_bounds U.card m ps.length).2.2
  have small := space
  rw [Segment.space] at small
  have length := records_length (G := G) nn
  obtain ⟨u,run,last,count,records,fr⟩ := h.generate sub weights num keys first selected parent
    spokes (by omega) gap sep below src pad cols (by omega)
  have reg := Frame.savedList run [0,1,12,13,18,19] (by cases trim <;> rfl)
  have sizeReg := (reg 12 (by decide)).trans h.size
  let d := (u.set 14 (.inl r)).set 15 (.inl (r-N))
  have setup : Exec w (positionTables r) u d 2 := by
    unfold positionTables
    exact thenDo 1 (exec_word (n := r) (by omega)) <|
      exec_wordSub (i := r) (j := N) rfl (by exact sizeReg) (by omega) (by omega)
  rw [length] at last
  have start : StreamInput d p k r (r-N) U.card m ps.length N :=
    ⟨(reg 0 (by decide)).trans h.nil,(reg 1 (by decide)).trans h.one,last,sizeReg,
      (reg 13 (by decide)).trans h.keys,rfl,rfl,(reg 18 (by decide)).trans levels,
      (reg 19 (by decide)).trans h.dest,count⟩
  obtain ⟨t,go,bit,cut,flow,rest,final⟩ := fromStream_spec pos depth ok start
    (data.keep (fun x hx => fr x (by omega))) nonempty
    (Algebraic.Record.keepSlice selected (by
      intro x _ hi
      rw [vertices_length] at hi
      exact fr x (by omega))) records sep (by omega) (by omega)
  exact ⟨t,(run.seq (setup.within.seq go)).mono (by unfold proposalTime; omega),
    bit,cut,flow,fun x hx => (rest x (by omega)).trans (fr x (by omega)),final⟩

end GraphAlgorithms.Congestion.Network.Regional
