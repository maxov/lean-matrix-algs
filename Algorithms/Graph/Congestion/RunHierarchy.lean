import Algorithms.Graph.Congestion.RunLevel
import Algorithms.Machine.Algebraic.Play

/-! Run all levels on a single register bank. The only per-tape
premise concerns local decisions on prefixes and regions reached by
that tape. Memory outside the designated interval survives all levels. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {b k w q H endAt : ℕ} {s : Data real 25} {body : Block}

def bound (q n b : ℕ) := q+b*n+(depth b+1)*2+n*5

theorem fits_level (n : ℕ) {i : ℕ} (hi : i < b) :
    (layout n b q i).limit ≤ bound q n b := by
  have le := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at le
  rw [Layout.space]
  simp only [layout,bound]
  omega

structure Rows (b q endAt : ℕ) (s : Data real 25) (r : Record V) (d : D) : Prop where
  head : Header (layout (Fintype.card V) b q r.1.length) d
  rows : OutputsSlice d.mem q (r.1.flatMap (Refinement.row (Fintype.equivFin V)))
  keep : ∀ j, j < q ∨ endAt ≤ j → d.mem j = s.mem j

def Local (G : Network V E) (b k w q H endAt : ℕ) (s : Data real 25) (body : Block)
    (r : Record V) (t : Fin (depth b) → Draw V b k) :=
  r.1.length < b → ∀ d, Rows b q endAt s r d →
    Prepares G r.1 (layout (Fintype.card V) b q r.1.length) (Fintype.equivFin V)
      (root t) w H endAt d body

def hierarchy (body : Block) : Code real 25 := Algebraic.play 0 1 (level body)

def totalCost (b n m H : ℕ) := b*(levelCost b n m H+3)+2

/-- A level may perform shared preparation before visiting regions.
Only the completed rows and the memory frame pass to the next level. -/
theorem playLevels_spec {tape : Tape V b k} {cost : ℕ}
    {P : Record V → (Fin (depth b) → Draw V b k) → Prop}
    (checks : SC.During (G.advance b k) P b ([],[]) tape)
    (step : ∀ r a d, r.1.length < b → P r a → Rows b q endAt s r d →
      ∃ u, ExecWithin w body d u cost ∧ Rows b q endAt s (G.advance b k r a) u)
    (fit : b < 2^w) (head : Header (layout (Fintype.card V) b q 0) (view (localReg 1) s))
    (count : s.regs 24 = .inl b) :
    let result := G.generate b k tape
    ∃ t, ExecWithin w (Algebraic.play 0 1 body) s t (b*(cost+3)+2) ∧
      OutputsSlice t.mem q (result.1.flatMap (Refinement.row (Fintype.equivFin V))) ∧
      t.regs 24 = .inl 0 ∧ ∀ j, j < q ∨ endAt ≤ j → t.mem j = s.mem j := by
  have ok := checks.withInvariant (I := fun i r => r.1.length = i)
    (next := fun r a => r.1.length < b ∧ P r a) (i := 0) rfl (by
      intro i hi r len a h
      exact ⟨⟨by omega,h⟩,by simp [advance,len]⟩)
  have init : Rows b q endAt s (([],[]) : Record V) (view (localReg 1) s) :=
    ⟨head,by simp [OutputsSlice],fun _ _ => rfl⟩
  obtain ⟨t,run,out,last⟩ := Algebraic.play_spec (b := cost)
    0 1 body (G.advance b k) _ (Rows b q endAt s)
    (fun _ _ h => ⟨h.head.zero,h.head.one⟩)
    (fun r a d guard => step r a d guard.1 guard.2) ok fit init count
  exact ⟨t,run,out.rows,last,out.keep⟩

theorem hierarchy_spec {tape : Tape V b k}
    (localRuns : SC.During (G.advance b k) (Local G b k w q H endAt s body) b ([],[]) tape)
    (limit : bound q (Fintype.card V) b ≤ endAt) (room : endAt < 2^w)
    (head : Header (layout (Fintype.card V) b q 0) (view (localReg 1) s))
    (count : s.regs 24 = .inl b) :
    let result := G.generate b k tape
    ∃ t, ExecWithin w (hierarchy body) s t (totalCost b (Fintype.card V) (Fintype.card E) H) ∧
      OutputsSlice t.mem q (result.1.flatMap (Refinement.row (Fintype.equivFin V))) ∧
      t.regs 24 = .inl 0 ∧ ∀ j, j < q ∨ endAt ≤ j → t.mem j = s.mem j := by
  have fit : b < 2^w := by unfold bound depth at limit; omega
  refine playLevels_spec (cost := levelCost b (Fintype.card V) (Fintype.card E) H)
    (body := level body) localRuns ?_ fit head count
  intro r a d hi prep h
  obtain ⟨u,go,next,rows,fr⟩ := level_spec r a (prep hi d h)
    ((fits_level _ hi).trans limit) room h.head h.rows
  exact ⟨u,go,next,rows,fun j hj => (fr j (hj.imp_left
    (fun lt => lt.trans_le (Nat.le_add_right ..)))).trans (h.keep j hj)⟩

end GraphAlgorithms.Congestion.Network.Traversal
