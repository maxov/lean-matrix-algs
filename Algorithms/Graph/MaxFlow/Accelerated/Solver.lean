import Algorithms.Graph.MaxFlow.Accelerated.Cost
import Algorithms.Graph.MaxFlow.Accelerated.Configure
import Algorithms.Graph.MaxFlow.Run

/-! Execute from the staged header, compact graph and sampled rows,
including the final scatter and in-place capacity rescaling. A successful
result occupies exactly the report format of the fair-flow implementation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance LevelOrder
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {ps : List (V → V)} {s t : V}
  {w p q : ℕ} {x : Machine} {ε : ℝ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "Y" => Setup.inverse ε
local notation "K" => qualityBound B (confidence B B)

variable (G) in
def Result {r : ℕ} (s t : V) (ε : ℝ) (y : Online.Flat.Exit r) :=
  ∃ (p : ℕ) (S : Finset V) (f : E → ℝ), y.1 = .inl p ∧ OutputsSlice y.2.mem p (report S f) ∧
    Separates s t S ∧ G.ApproxMax s t ε (G.sent S f) f ∧ G.cut S ≤ (1+ε)*G.sent S f

private theorem restore {f : ↥(live G.cap) → ℝ} {S : Finset V}
    (pos : 0 < ε) (bit : valid G.solverGraph s t ε S f = true)
    (out : slice 4 reportEnc w (1,List.ofFn (COO.flatten (indicator S)),
      List.ofFn (COO.flatten (G.restore (f ∘ (orderPerm G.liveOrder).symm)))) x) :
    real.validMove w (x.regs 4) = true ∧ Result G s t ε (x.regs 4,x) := by
  obtain ⟨sep,ans,cut⟩ := (valid_iff _ _ _ _ _ _ pos).mp bit
  obtain ⟨p,ptr,fit,_,stored,_⟩ := out
  let r := G.solverGraph.sent S f
  change G.solverGraph.cut S ≤ (1+ε)*r at cut
  rw [solverGraph,reindex_cut] at cut
  have norm : G.normalized.ApproxMax s t ε r (f ∘ (orderPerm G.liveOrder).symm) :=
    ⟨ans.1,(reindex_bounded _).mp ans.2.1,
      (G.normalized.reindex_net (orderPerm G.liveOrder) f).symm.trans ans.2.2.1,
      fun _ h => (value_le_cut sep h).trans cut⟩
  obtain ⟨flow,cert⟩ := ApproxMax.restore sep norm cut
  refine ⟨by rw [ptr]; exact decide_eq_true fit,p,S,_,ptr,stored,sep,?_⟩
  rw [G.sent_eq s t _ _ sep flow.2.2.1]
  exact ⟨flow,cert⟩

def finish (n k b q : ℕ) : Workspace.Program :=
  .seq enter <| .seq (Search.run q (pitch n k b) (page n k b) (entries k b))
    (Expanded.report 34 35 59 17 19)

def finishTime (n m k b y : ℕ) :=
  (1+(129+8)) + (work n k b y + (48+7*n+19*k+4*m))

set_option maxHeartbeats 700000 in
theorem finish_spec (ne : s ≠ t) (pos : 0 < ε) (hi : ε ≤ 1) (len : ps.length = B+1)
    (ok : G.Approximates ps K)
    (data : Pages G s t ps (dim N A B) (width B) B (calls B Y) (ε/2) (1+ε) x)
    (bank : OutputsSlice x.mem q (child N A B Y))
    (fit : Expanded.limit (pitch N A B) A N M ≤ q) (room : q+64 < 2^w) :
    ∃ y, ExecWithin w (finish N A B q) x y (finishTime N M A B Y) ∧
      real.validMove w (y.regs 4) = true ∧ Result G s t ε (y.regs 4,y) := by
  have size : 0 < N := Fintype.card_pos_iff.mpr ⟨s⟩
  obtain ⟨dims,cap,wide⟩ := sizes (G := G.solverGraph) size len
  have lim := fit.trans_lt ((Nat.le_add_right ..).trans_lt room)
  obtain ⟨d,first,ready,regs,res,keep⟩ := enter_spec len dims data lim
  obtain ⟨lo,bound⟩ := quality_bound G.solver_input.pos
  have enough : 4*K ≤ (width B : ℝ) := by
    unfold width
    push_cast
    linarith only [bound]
  have compressed := (G.normalized_approximates_iff (zero_le_one.trans lo)).mpr ok
  have ctrl := (G.solver_approximates.mpr compressed).controls.reindex (decode V ps.length)
  have past : 64+32*pitch N A B ≤ q := by
    unfold Expanded.limit Expanded.offset Expanded.start at fit
    omega
  obtain ⟨cols,count⟩ := counts (E := ↥(live G.cap)) len
  have childBank := Record.keepSlice (other := d.mem) bank
    (fun j le _ => keep _ (past.trans le))
  unfold child at childBank
  rw [← cols,← count] at childBank
  obtain ⟨e,S,f,go,h,ans,check,high,good⟩ := Search.run_spec («B» := B) dims (by omega)
    ne ready regs res cap wide past room childBank lo G.solver_input.ratio enough pos hi
      (Setup.inverse_ge ε)
  have pass := good ctrl
  rw [ite_eq_left pass] at check
  obtain ⟨y,ret,out⟩ := Expanded.report_spec h.ready h.vertices h.edges check ans.cutAt ans.flow
    (by decide) (Record.keepSlice data.params (fun j le _ => (high j le).trans (keep j le))) lim
  rw [flatten_reindex G.liveOrder] at out
  have cost := work_bound («Y» := Y) G.solver_input size len
  rw [count] at go
  refine ⟨_,first.seq ((go.within.mono cost).seq ret),restore pos pass ?_⟩
  rw [← G.restore_result G.liveOrder]
  exact out

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
