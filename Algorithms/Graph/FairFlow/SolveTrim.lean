import Algorithms.Graph.FairFlow.PadTrim
import Algorithms.Graph.FairFlow.ProposalBudget
import Algorithms.Graph.FairFlow.Theory.CandidateCut

/-! Execute the post-pruning fair call directly from survivor flags
and trim capacities. Keep the mask and caller's label table intact. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {E : Type} [Fintype E] [DecidableEq E] {G : Network V E} {ps : List (V → V)}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length
local notation "base" => trimKeys z A.card
local notation "ans" => candidate G b ps U c nn

def solveTrim (r b : ℕ) : Block :=
  .seq selectTrim (.seq (fromAdjacency true r b (3/2)) padTrim)

theorem TrimStart.solve (start : TrimStart s a pool A.card N j z d ps.length)
    (sub : U ⊆ A) (weights : IndexedWeights G ord a w s)
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (mask : OutputsSlice s.mem d (flags A U)) (cols : SpokesOn A U c (trimAddress z A.card) s.mem)
    (tables : TestTables G ps r w s.mem) (pos : 0 < b) (len : ps.length ≤ b)
    (nonempty : 0 < N) (ok : G.ComputedCall (3/2) b ps U c nn)
    (gap : pool+N ≤ j) (lo : j+A.card ≤ d) (low : d+N ≤ z)
    (space : base+U.card+3+Segment.space size+N ≤ r) :
    ∃ t, ExecWithin w (solveTrim r b) s t
        (A.card*21+42+(proposalTime G A U ps.length m+10*G.scheduledFee b ps U c (3/2))) ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl z ∧
      OutputsSlice t.mem z (flags A (leaves ans.1)) ∧
      ∀ i, i < z ∨ r ≤ i → t.mem i = s.mem i := by
  have fit := tables.fit
  have h := Segment.fit size
  have small := space
  rw [Segment.space] at small
  have page := (pitch_bounds U.card m ps.length).1
  have v : U.card+3 ≤ (ps.length+1)*(U.card+3) := Nat.le_mul_of_pos_left (U.card+3) (Nat.succ_pos ps.length)
  have lim := Nat.le_mul_of_pos_right (ps.length+1) (by omega : 0 < U.card+3)
  have pad : z+3*A.card = base := rfl
  have card := card_le_univ A
  obtain ⟨u,go,input,count,src,first,depth,keys,save,fr⟩ := start.select sub parent mask
    weights.addr gap lo low (by omega : ps.length+1 < 2^w) (by omega)
  have preserved (i) (hi : i < base ∨ r ≤ i) := fr i (by omega)
  have call : G.ComputedCall (↑((3/2) : ℚ)) b ps U c nn := by norm_num; exact ok
  obtain ⟨y,run,_,cut,_,safe,ptr,one,_,_,stride⟩ := input.proposal sub
    (weights.keep (fun i hi => preserved i (by omega))) count src first depth keys
    (Algebraic.Record.keepSlice parent (by
      intro i _ hi
      rw [vertices_length] at hi
      exact preserved i (by omega)))
    (trim := true) (spokes := cols.keep (by
      intro k i _ hi
      have endAt : trimAddress z A.card k+A.card ≤ z+3*A.card := positions_le true z A.card k
      exact preserved i (by omega)))
    (data := tables.keep (fun i hi => preserved i (by omega))) (pos := pos) (depth := len)
    (nonempty := nonempty) (ok := call) (gap := by omega) (sep := by omega)
    (below := gap) (src := by omega) (pad := by omega) (cols := pad.le.trans (by omega)) (space := space)
  obtain ⟨t,finish,nil,unit,dest,out,rest⟩ := padTrim_spec sub candidate_leaves one ptr stride
    (Algebraic.Record.keepSlice save (by
      intro i _ hi
      change i < base+U.card+3 at hi
      exact safe i (.inl hi)))
    (Algebraic.Record.keepSlice mask (by
      intro i _ hi
      rw [flags,column_length] at hi
      exact (safe i (by omega)).trans (preserved i (by omega)))) cut (by omega) (by omega)
    (by omega) (by omega : base+U.card+3+Segment.space size ≤ 2^w)
  rw [show (↑((3/2) : ℚ) : ℝ) = 3/2 by norm_num] at run
  exact ⟨t,(go.seq (run.seq finish)).mono (by omega),nil,unit,dest,out,
    fun i hi => (rest i (by omega)).trans ((safe i (by omega)).trans (preserved i (by omega)))⟩

end GraphAlgorithms.Congestion.Network.Regional
