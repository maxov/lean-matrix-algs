import Algorithms.Graph.FairFlow.Theory.TreeCost
import Algorithms.Matrix.Workspace.Transfers
import Algorithms.Graph.FairFlow.Pass

/-! Store the spanning forest in reverse discovery order. Transfer each balance to its parent and add the scaled correction directly to the accumulated flow. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

open Indexed.Transfers

def moves (G : Network V E) (xs : List (E × Bool)) : List (Move V E) :=
  xs.map fun x => ⟨G.child x,G.parent x,x.1,if x.2 then -1 else 1⟩

def tree (G : Network V E) := cells (moves G G.spanning)

theorem tree_size (G : Network V E) : (tree G).length = G.spanning.length*4 ∧
    G.spanning.length ≤ Fintype.card V := by
  rw [tree,cells_length,moves,List.length_map]
  exact ⟨rfl,by simpa using G.spanning_spec.length⟩

variable [DecidableEq E]

omit [Fintype V] [Fintype E] in
theorem transfers_eq (G : Network V E) (xs : List (E × Bool)) (c : ℝ) (f : E → ℝ) (d : V → ℝ) :
    result c f d (moves G xs) = (f+c • (G.gather d xs).1,(G.gather d xs).2) := by
  induction xs with
  | nil => simp [result,moves,gather]
  | cons x xs ih =>
    have eq : G.gather d (x::xs) = G.gatherStep x (G.gather d xs).1 (G.gather d xs).2 := by
      rw [gatherStep_eq,gather]
    rw [eq]
    simp only [moves,result,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]
    apply Prod.ext
    · funext e
      by_cases h : e = x.1
      · subst e
        simp [Move.apply,gatherStep]
        split <;> ring
      simp [Move.apply,gatherStep,h]
    rfl

end GraphAlgorithms.Congestion.Network.Balance
