import Algorithms.Graph.FairFlow.SaveHeader
import Algorithms.Graph.FairFlow.PrepareLevel

/-! Prepare pruning data once per nonempty hierarchy level. No game
can run on an empty graph, so that branch skips the division by n. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open RAMLib.Registers
variable {b : ℕ} {u : Data real 25}

def shared (G : Network V E) (r w : ℕ) (ps : List (V → V)) (s : D) :=
  0 < Fintype.card V → TestTables G ps r w s.mem

def tableLevel (r : ℕ) : Block := .branch (belowLength 0 2) (saveHeader r) .skip

theorem testLimit_mono {i b : ℕ} (le : i ≤ b) (r n : ℕ) :
    testLimit r i n ≤ testLimit r b n := by
  have := Nat.mul_le_mul_right n le
  unfold testLimit cutLimit
  omega

theorem testTime_mono {i b : ℕ} (le : i ≤ b) (n m : ℕ) :
    testTime n m i ≤ testTime n m b := by
  unfold testTime cutTime
  gcongr

theorem WeightInput.setupRows (h : WeightInput G enumV q a p w (view (localReg 1) u))
    (adj : G.Adjacency q) (first : OutputsSlice u.mem (p+N) (Refinement.row enumV id))
    (low : 3 ≤ a) (space : bound (p+N+N) N b+3 ≤ r)
    (room : testLimit r b N < 2^w) :
    SetupRows b w (p+N+N) (testLimit r b N) (testTime N (Fintype.card E) b+15) u
      (tableLevel r) (shared G r w) := by
  intro state short d rows
  have hi := testLimit_mono (show state.1.length+1 ≤ b from short) r N
  have le : r ≤ testLimit r b N := le_trans (by omega : r ≤ r+b*N+N*N) (le_max_left ..)
  have lim := fits_level (q := p+N+N) N short
  have more := (show (layout N b (p+N+N) state.1.length).Fits w from
    lim.trans_lt (by omega)).bounds
  have check := wordLt_eval (Nat.two_pow_pos w) more.2.2.2.2.2.1 rows.head.zero rows.head.size
  by_cases pos : 0 < N
  · have space' : p+N+N+state.1.length*N+N+3 ≤ r := by
      have lower := more.1.trans (more.2.1.trans
        (more.2.2.1.trans (more.2.2.2.1.trans more.2.2.2.2.1)))
      have bound := lower.trans lim
      simp only [layout] at bound
      omega
    have wt := h.keep (t := d) (fun i hi => rows.keep i (.inl (by omega)))
    obtain ⟨v,⟨j,cost,run⟩,next,tables,safe⟩ := wt.saveHeader adj rows.head pos low space'
      more.2.2.2.2.2.2 (hi.trans_lt room) (rows.all first)
    have bound := testTime_mono short.le N (Fintype.card E)
    refine ⟨v,⟨j+1,by omega,.branch_pos (check.trans (by simp [pos])) run⟩,
      ⟨next,?_,fun i h => (safe i (by omega)).trans (rows.keep i h)⟩,fun _ => tables⟩
    apply Algebraic.Record.keepSlice rows.rows
    intro i _ hj
    rw [Algebraic.Record.cells_length _ (Refinement.row_length enumV)] at hj
    exact safe i (by omega)
  exact ⟨d,⟨2,by omega,.branch_neg (check.trans (by simp [pos])) .skip⟩,rows,
    fun ne => (pos ne).elim⟩

end GraphAlgorithms.Congestion.Network.Traversal
