import Algorithms.Graph.FairFlow.Theory.Stage

/-! Seed selection with a table of boundary capacities. During the
scan store only the winning row index and its cost. Form the
oriented set just once after the scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} (G : Network V E) (C : I → Finset V) (s t : V)

def pickSeed (cost : I → ℝ) (start : ℝ) : List I → (Option I × ℝ) × ℕ
  | [] => ((none,start),0)
  | i::is =>
    let (old,n) := pickSeed cost start is
    if (s ∈ C i ↔ t ∈ C i) ∨ old.2 ≤ cost i then (old,n+1)
    else ((some i,cost i),n+1)

def readSeed : Option I → Finset V
  | none => {s}
  | some i => if s ∈ C i then C i else (C i)ᶜ

theorem pickSeed_spec (xs : List I) :
    let (z,n) := pickSeed C s t (fun i => G.cut (C i)) (G.cut {s}) xs
    readSeed C s z.1 = G.seed C s t xs ∧ z.2 = G.cut (G.seed C s t xs) ∧ n = xs.length := by
  classical
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i is ih =>
    rw [pickSeed,seed]
    generalize pickSeed C s t (fun i => G.cut (C i)) (G.cut {s}) is = a at ih ⊢
    obtain ⟨⟨u,v⟩,n⟩ := a
    obtain ⟨eq,rfl,rfl⟩ := ih
    dsimp only
    split
    · exact ⟨eq,rfl,rfl⟩
    simp only [readSeed,List.length_cons]
    split <;> simp [cut_compl]

end GraphAlgorithms.Congestion.Network
