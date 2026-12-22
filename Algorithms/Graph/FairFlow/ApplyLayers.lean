import Algorithms.Graph.FairFlow.RoundSigns
import Algorithms.Graph.Congestion.BuildLayer
import Algorithms.Matrix.Sparse.Theory.Reindex
import Algorithms.Matrix.Sparse.Chain

/-! Replay every stored update on the sign vector in regional order.
The same vector is overwritten at each step. Matrices remain available
for later rounds, and the empty history leaves the vector untouched. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib Cslib.GenericRAM Cslib.GenericRAM.Algebraic Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {A : Finset V} {w p q r : ℕ} {s : D} {y : Position V} {ls : G.Stack A}

def physical (A : Finset V) := (regionOrder A).trans A.equivFin

theorem column_iff (f : V → ℝ) :
    OutputsSlice s.mem q (column A f) ↔ Holds s q (COO.pack A f ∘ physical A) := by
  have eq : COO.pack A f ∘ physical A = fun i => f (regionOrder A i) := by
    funext i
    simp [COO.pack,physical]
  rw [eq]
  constructor
  · intro h i
    simpa [column] using h i.val (by simpa only [column,List.length_ofFn] using i.isLt)
  intro h i hi
  simpa [column] using h ⟨i,by simpa [column] using hi⟩

def operator (A : Finset V) {k : ℕ} (l : Layer A.card k) :=
  l.op.reindex (physical A) (physical A)

theorem layerSpace (ls : G.Stack A) :
    (COO.Chain.cells (operator A) ls).length ≤ ls.length*(12*G.regionSize A+3) := by
  apply (COO.Chain.cells_length_le (operator A) ls (fun a => a.bound)).trans
  apply Nat.mul_le_mul_left
  have := G.entry_limit A
  omega

theorem applyLayers (hist : G.LayerHistory A y ls) (ε : V → Bool)
    (head : COO.Chain.Header A.card p q r s)
    (mat : OutputsSlice s.mem p (COO.Chain.cells (operator A) ls))
    (vec : OutputsSlice s.mem q (column A (projection initial ε)))
    (lo : q+A.card ≤ p) (hi : p+(COO.Chain.cells (operator A) ls).length = r)
    (room : r+A.card < 2^w) :
    ∃ t, ExecWithin w COO.Chain.run s t (ls.length*(75*G.regionSize A+23)+2) ∧
      OutputsSlice t.mem q (column A (projection y.rows ε)) ∧
      ∀ j, (j < q ∨ q+A.card ≤ j) → (j < r ∨ r+A.card ≤ j) → t.mem j = s.mem j := by
  rw [column_iff,projection_initial] at vec
  have sz : Fintype.card ↥A = A.card := Fintype.card_coe _
  obtain ⟨t,go,_,out,fr⟩ := COO.Chain.run_spec (operator A) ls
    (by rw [sz]; exact head) mat vec (by rw [sz]; exact lo) hi (by rw [sz]; exact room)
  have cost := COO.Chain.work_le ls Layer.z (Fintype.card ↥A) (fun l => l.bound)
  rw [sz] at cost fr go
  have rate : 11*A.card+16*G.entryLimit A+23 ≤ 75*G.regionSize A+23 := by
    have := G.entry_limit A
    have := G.induced_size A
    omega
  refine ⟨t,go.within.mono (cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ rate) _)),?_,fr⟩
  rw [column_iff,hist]
  unfold Layer.eval
  rw [← COO.reindex_fold (physical A) Layer.op ls]
  exact out

end GraphAlgorithms.Congestion.Network.Traversal
