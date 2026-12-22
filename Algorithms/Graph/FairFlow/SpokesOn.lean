import Algorithms.Graph.FairFlow.SpokeRows

/-! A compact fair instance reads each of its three capacity columns
only at retained vertices. Entries outside this set need not be zero. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib Finset Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A U : Finset V}
    {c : Option Bool → V → ℝ} {p : Option Bool → ℕ} {z : ℕ}
    {mem other : ℕ → ℕ ⊕ ℝ}

def SpokesOn (A U : Finset V) (c : Option Bool → V → ℝ) (p : Option Bool → ℕ)
    (mem : ℕ → ℕ ⊕ ℝ) :=
  ∀ i, ∃ f, OutputsSlice mem (p i) (column A f) ∧ ∀ v ∈ U, f v = c i v

theorem SpokesOn.keep (h : SpokesOn A U c p mem)
    (same : ∀ i j, p i ≤ j → j < p i+A.card → other j = mem j) : SpokesOn A U c p other := by
  intro i
  obtain ⟨f,vals,eq⟩ := h i
  exact ⟨f,Algebraic.Record.keepSlice vals (by rw [column_length]; exact same i),eq⟩

def gameAddress (z n : ℕ) (i : Option Bool) := z+(spokeIndex i).val*n

theorem SpokeRows.on (h : SpokeRows A c z mem) : SpokesOn A U c (gameAddress z A.card) mem :=
  fun i => ⟨c i,h i,fun _ _ => rfl⟩

def trimAddress (z n : ℕ) : Option Bool → ℕ
  | some true => z
  | some false => z+n
  | none => z+n+n

end GraphAlgorithms.Congestion.Network.Traversal
