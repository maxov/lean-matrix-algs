import Algorithms.Graph.FairFlow.VisitMask

/-! A level-wide setup routine may install read-only data above the
regional workspace. The standard traversal still handles every region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {b k w r p a H endAt outer cost : ℕ}
    {game setup : Block} {s : Data real 25} {q : Buckets V (E ⊕ E)}
    {P : List (V → V) → D → Prop}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def SetupRows (b w r outer cost : ℕ) (s : Data real 25) (setup : Block)
    (P : List (V → V) → D → Prop) :=
  ∀ state : Record V, state.1.length < b → ∀ d, Rows b r outer s state d →
    ∃ u, ExecWithin w setup d u cost ∧ Rows b r outer s state u ∧ P state.1 u

def preparedLevel (setup game : Block) : Block :=
  .seq setup (level (decideRegion weigh (.seq game rightWeight)))

def preparedCost (n m b H cost : ℕ) := b*(cost+levelCost b n m (H+86)+3)+2

theorem preparedHierarchy {tape : Tape V b k}
    (prepare : SetupRows b w (r+N) outer cost s setup P)
    (games : SC.During (G.advance b k) (Supported G b k w (r+N) H endAt outer s game P)
      b ([],[]) tape)
    (adj : G.Adjacency q) (input : WeightInput G enumV q a p w (view (localReg 1) s))
    (sep : p+N ≤ r) (first : OutputsSlice s.mem r (Refinement.row enumV id))
    (limit : bound (r+N) N b ≤ endAt) (high : endAt ≤ outer) (room : outer < 2^w)
    (head : Header (layout N b (r+N) 0) (view (localReg 1) s)) (count : s.regs 24 = .inl b) :
    let result := G.generate b k tape
    ∃ t, ExecWithin w (Algebraic.play 0 1 (preparedLevel setup game)) s t
        (preparedCost N (Fintype.card E) b H cost) ∧
      OutputsSlice t.mem r ((id::result.1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧ ∀ j, j < r+N ∨ outer ≤ j → t.mem j = s.mem j := by
  have fit : b < 2^w := by unfold bound depth at limit; omega
  obtain ⟨t,go,out,last,fr⟩ := playLevels_spec
    (cost := cost+levelCost b N (Fintype.card E) (H+86)) (body := preparedLevel setup game)
    games (by
      intro state tape d hi call rows
      obtain ⟨u,prep,ready,data⟩ := prepare state hi d rows
      obtain ⟨stored,prev⟩ := ready.previous input sep first
      have small := (fits_level _ hi).trans limit
      have space := high.trans_lt room
      have le := small.trans_lt space
      have addr : (layout N b (r+N) state.1.length).base = r+state.1.length*N+N+N := by
        simp only [layout]; omega
      have lower := sep.trans (Nat.le_add_right r (state.1.length*N))
      have run := (call hi u ready data).divide stored adj prev lower addr small space
      have ok := decideRegion_spec (stored.weighs adj le addr lower prev) run
      rw [show 29+(H+49)+8 = H+86 by omega] at ok
      obtain ⟨v,exec,next,done,keep⟩ := level_spec state tape ok small space ready.head ready.rows
      exact ⟨v,prep.seq exec,next,done,fun j hj =>
        (keep j (by omega)).trans (ready.keep j hj)⟩)
    fit head count
  exact ⟨t,go,joinSlices (Algebraic.Record.keepSlice first (fun i _ hi => fr i (.inl (by
    rw [Refinement.row_length] at hi; exact hi)))) (by rw [Refinement.row_length]; exact out),last,fr⟩

end GraphAlgorithms.Congestion.Network.Traversal
