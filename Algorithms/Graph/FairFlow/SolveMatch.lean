import Algorithms.Graph.FairFlow.MatchArguments
import Algorithms.Graph.FairFlow.ResumeMatch
import Algorithms.Graph.FairFlow.ProposalBudget
import Algorithms.Graph.FairFlow.SpokeForms

/-! Solve a matching call on the whole parent region. The output
cut replaces the projection while the flow stays in edge order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
variable {V : Type} [Fintype V] [DecidableEq V] {A W : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {E : Type} [Fintype E] [DecidableEq E] {G : Network V E} {ps : List (V → V)}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ A → 0 ≤ c i v}
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
local notation "m" => arcCount G A c nn
local notation "size" => rowPitch A.card m ps.length
local notation "ans" => candidate G b ps A c nn
local notation "δ" => tolerance (gameRounds b (confidence b b))

def solveMatch (p r b : ℕ) : Block :=
  .seq (openMatch p) (.seq (fromAdjacency false r b (1+roundTolerance b)) resumeMatch)

theorem ProposalStart.matching (start : ProposalStart s a pool A.card N j z d ps.length)
    (weights : IndexedWeights G ord a w s)
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (cols : SpokeRows A c (z+A.card) s.mem)
    (tables : TestTables G ps r w s.mem) (pos : 0 < b) (len : ps.length ≤ b)
    (nonempty : 0 < N) (ok : G.ComputedCall (1+δ) b ps A c nn)
    (gap : pool+N ≤ j) (lo : j+A.card ≤ d) (low : d+A.card ≤ z)
    (hi : z+4*A.card ≤ p) (space : p+3+Segment.space size+N ≤ r) :
    ∃ t, ExecWithin w (solveMatch p r b) s t
        (A.card*7+33+(proposalTime G A A ps.length m+10*G.scheduledFee b ps A c (1+δ))) ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl z ∧
      t.regs 6 = .inl size ∧ t.regs 23 = .inl m ∧
      OutputsSlice t.mem d (flags A (leaves ans.1)) ∧
      OutputsSlice t.mem (Segment.page (p+3) size 19)
        ((edges G ord (regionOrder A) c nn).map (fun i => .inr (ans.2 i))) ∧
      ∀ i, (i < d ∨ d+A.card ≤ i) → i < p ∨ r ≤ i → t.mem i = s.mem i := by
  have fit := tables.fit
  have page := pitch_bounds A.card m ps.length
  have v : A.card+3 ≤ (ps.length+1)*(A.card+3) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have lim := Nat.le_mul_of_pos_right (ps.length+1) (by omega : 0 < N)
  have pg := Segment.page_bounds (p+3) size 19
  obtain ⟨u,go,input,count,src,first,depth,save,fr⟩ := start.openMatch_spec
    weights.addr gap lo low (p := p) (by omega) (by omega : ps.length+1 < 2^w) (by omega)
  have keys : OutputsSlice u.mem j (Network.vertices enumV A) := by
    apply Algebraic.Record.keepSlice parent
    intro i _ hi
    rw [vertices_length] at hi
    exact fr i (.inl (by omega))
  have call : G.ComputedCall (↑(1+roundTolerance b : ℚ)) b ps A c nn := by
    simpa only [Rat.cast_add,Rat.cast_one,roundTolerance_eq] using ok
  obtain ⟨y,run,_,cut,flow,safe,ptr,one,_,arcs,stride⟩ := input.proposal (Subset.refl A)
    (weights.keep (fun i hi => fr i (by omega))) count src first depth keys keys
    (trim := false) (spokes := cols.on.keep (by
      intro k i _ lt
      have endAt : gameAddress (z+A.card) A.card k+A.card ≤ z+A.card+3*A.card :=
        positions_le false _ _ k
      exact fr i (by omega)))
    (data := tables.keep (fun i hi => fr i (by omega))) (pos := pos) (depth := len)
    (nonempty := nonempty) (ok := call) (gap := gap) (sep := by omega)
    (below := gap) (src := by omega) (pad := by omega) (cols := by omega) (space := space)
  obtain ⟨t,finish,nil,unit,dest,pitch,number,out,rest⟩ := resumeMatch_spec one ptr stride arcs
    (Algebraic.Record.keepSlice save (by
      intro i _ hi
      change i < p+3 at hi
      exact safe i (.inl hi))) cut low (by omega) (by omega) (by omega)
    (by omega : p+3+Segment.space size ≤ 2^w)
  rw [Rat.cast_add,Rat.cast_one,roundTolerance_eq] at run
  refine ⟨t,(go.within.seq (run.seq finish)).mono (by omega),nil,unit,dest,pitch,number,out,
    Algebraic.Record.keepSlice flow (fun i hi _ => rest i (by omega)),?_⟩
  exact fun i away hx => (rest i away).trans ((safe i (by omega)).trans (fr i (by omega)))

end GraphAlgorithms.Congestion.Network.Regional
