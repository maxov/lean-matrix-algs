import Algorithms.Graph.Congestion.Weighs

/-! Compose the measured weight pass with the full hierarchy loop.
The only remaining local callback builds a trim mask and measures
the right child of a positive-weight region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Sequence RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {b k w a p r H endAt : ℕ} {s : Data real 25}
    {q : Buckets V (E ⊕ E)} {game : Block}

def Splits (G : Network V E) (b k w j H endAt : ℕ) (s : Data real 25) (game : Block)
    (state : Record V) (t : Fin (depth b) → Draw V b k) :=
  state.1.length < b → ∀ d, Rows b j endAt s state d →
    Divides G state.1 (layout (Fintype.card V) b j state.1.length) (Fintype.equivFin V)
      (root t) w H endAt d (fun _ _ => True) game

omit [DecidableEq V] [Fintype E] [FairRoutine V E] in
theorem Rows.previous {d : D} {state : Record V}
    (rows : Rows b (r+Fintype.card V) endAt s state d)
    (input : WeightInput G (Fintype.equivFin V) q a p w (view (localReg 1) s))
    (sep : p+Fintype.card V ≤ r) (first : OutputsSlice s.mem r (Refinement.row (Fintype.equivFin V) id)) :
    WeightInput G (Fintype.equivFin V) q a p w d ∧
      OutputsSlice d.mem (r+state.1.length*Fintype.card V)
        (Refinement.row (Fintype.equivFin V) (last id state.1)) := by
  refine ⟨input.keep (fun i low => rows.keep i (.inl (by omega))),previous_row ?_ rows.rows⟩
  exact Algebraic.Record.keepSlice first (fun i _ lt => rows.keep i (.inl (by
    rw [Refinement.row_length] at lt; exact lt)))

theorem weightedHierarchy {tape : Tape V b k}
    (adj : G.Adjacency q) (input : WeightInput G (Fintype.equivFin V) q a p w (view (localReg 1) s))
    (sep : p+Fintype.card V ≤ r) (first : OutputsSlice s.mem r (Refinement.row (Fintype.equivFin V) id))
    (games : SC.During (G.advance b k) (Splits G b k w (r+Fintype.card V) H endAt s game)
      b ([],[]) tape)
    (limit : bound (r+Fintype.card V) (Fintype.card V) b ≤ endAt) (room : endAt < 2^w)
    (head : Header (layout (Fintype.card V) b (r+Fintype.card V) 0) (view (localReg 1) s))
    (count : s.regs 24 = .inl b) :
    let result := G.generate b k tape
    ∃ t, ExecWithin w (hierarchy (decideRegion weigh game)) s t
        (totalCost b (Fintype.card V) (Fintype.card E) (H+37)) ∧
      OutputsSlice t.mem r ((id::result.1).flatMap (Refinement.row (Fintype.equivFin V))) ∧
      t.regs 24 = .inl 0 ∧ ∀ j, j < r+Fintype.card V ∨ endAt ≤ j → t.mem j = s.mem j := by
  let n := Fintype.card V
  have localRuns : SC.During (G.advance b k)
      (Local G b k w (r+n) (H+37) endAt s (decideRegion weigh game)) b ([],[]) tape := by
    apply games.mono
    intro state t call hi d rows
    obtain ⟨h,prev⟩ := rows.previous input sep first
    have fit : (layout n b (r+n) state.1.length).Fits w :=
      ((fits_level _ hi).trans limit).trans_lt room
    rw [show H+37 = 29+H+8 by omega]
    exact decideRegion_spec (h.weighs adj fit (by simp [layout,n]; omega)
      (sep.trans (Nat.le_add_right ..)) prev) (call hi d rows)
  obtain ⟨t,go,out,last,fr⟩ := hierarchy_spec localRuns limit room head count
  refine ⟨t,go,?_,last,fr⟩
  exact joinSlices (Algebraic.Record.keepSlice first (fun i _ hi => fr i (.inl (by
    rw [Refinement.row_length] at hi; exact hi)))) (by rw [Refinement.row_length]; exact out)

end GraphAlgorithms.Congestion.Network.Traversal
