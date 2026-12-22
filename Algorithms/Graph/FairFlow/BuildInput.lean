import Algorithms.Graph.FairFlow.BuildForest
import Algorithms.Graph.FairFlow.OwnerTables

/-! The owner arrays determine the seed, signed memberships and cost keys.
This layout includes the three expanded pages in scan order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open COO Indexed.Boundary
variable {J : Type} [Fintype J] {o : Layered C J}

open RAMLib.Algebraic
variable {c : ℝ}

def layoutArgs (G : Network V E) (C : I → Finset V) (o : Layered C J) (N T L M : ℕ)
    (u : V) (δ c : ℝ) : ℕ → Cell
  | 47 => .inl (base (stride N) 1+(cells G.endpoints).length)
  | 48 => .inl (base (stride N) 7+(ownerCells C u o).length)
  | 50 => .inl (Fintype.card V+1)
  | 55 => .inl (nz C)
  | 56 => .inl (base (stride N) 2+1)
  | 57 => .inl (base (stride N) 3+COO.weights (nz C))
  | 58 => .inl (base (stride N) 2+COO.columns (Fintype.card E))
  | 59 => .inl (base (stride N) 2+COO.weights (Fintype.card E))
  | j => fairArgs G C N T L M δ c j

def layoutData (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (u v : V) : ℕ → Cells
  | 3 => signedCells o u
  | 0 => fields (0 : Vec (Fintype.card (Option I)+1))
  | 6 => keys (terminals u v)
  | 7 => ownerCells C u o
  | 8 => costCells o u
  | 2 => G.indexed.cells
  | 5 => seedCells o u
  | _ => []

def layoutInput (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (N T L M : ℕ) (u v : V) (δ c : ℝ) :=
  encode (stride N) 9 (layoutArgs G C o N T L M u δ c) (layoutData G C o u v)

omit [DecidableEq V] in
theorem owner_length (C : I → Finset V) (u : V) (o : Layered C J) :
    (ownerCells C u o).length = (Fintype.card J+1)*(Fintype.card V+1) := by
  rw [ownerCells,Record.cells_length labels labels_length]
  simp [owners]

omit [DecidableEq V] in
theorem endpoint_length (G : Network V E) : (cells G.endpoints).length = Fintype.card E*3 := by
  rw [cells_length]
  simp [endpoints]

omit [DecidableEq V] in
theorem layoutArgs_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (size : (ownerCells C u o).length < stride N) (T L M : ℕ) (δ c : ℝ) :
    ∀ j, 34 ≤ j → j < 64 → admissible w (layoutArgs G C o N T L M u δ c j) = true := by
  intro j lo hi
  have other := fairArgs_valid dim room T L M δ c j lo hi
  have := dim.vertices
  have := dim.edges
  have := dim.entries
  unfold stride at room size
  unfold layoutArgs
  split <;> first | exact other |
    (try simp only [endpoint_length,nz,balance_size,COO.weights,COO.columns,base,stride])
  all_goals exact decide_eq_true (by omega)

theorem layoutInput_fits (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (size : (ownerCells C u o).length < stride N) (T L M : ℕ) (v : V) (δ c : ℝ) :
    InputFits w (layoutInput G C o N T L M u v δ c) := by
  apply Workspace.fits room (by decide) (layoutArgs_valid dim room size _ _ _ _ _)
  intro i hi
  have := dim.vertices
  have := dim.edges
  have := dim.rows
  have := dim.entries
  have other := fairData_valid dim room u v
  unfold stride at room
  obtain ⟨π,signed,cost⟩ := signedCells_eq o u
  obtain ⟨σ,seed⟩ := seedCells_eq o u
  unfold layoutData
  split
  · rw [signed]
    exact triples_valid ((unscaled C).retain π) (by simp; omega) (by omega)
      (by unfold nz; rw [balance_size]; omega)
  · exact fields_valid _
  · exact keys_valid _ (by omega)
  · exact labels_valid (by rw [Fintype.card_option]; omega) _
  · rw [cost]; exact keys_valid _ (by rw [Fintype.card_option]; omega)
  · exact other 2 (by decide)
  · rw [seed]
    exact triples_valid ((seedTable C u).retain σ) (by rw [Fintype.card_option]; omega)
      (by omega) (by rw [seed_size]; omega)
  simp [Record.Valid]

end GraphAlgorithms.Congestion.Network.Balance
