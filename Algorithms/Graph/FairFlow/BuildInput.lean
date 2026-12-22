import Algorithms.Graph.FairFlow.BuildForest
import Algorithms.Graph.FairFlow.OwnerTables

/-! The owner arrays determine the seed, signed memberships and cost keys.
Only the owner labels are supplied for the three tables. -/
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

def tableHeader (prev : ℕ → Cell) (n m edges owners z N : ℕ) : ℕ → Cell
  | 47 => .inl (base (stride N) 6+edges)
  | 48 => .inl (base (stride N) 1+owners)
  | 50 => .inl (n+1)
  | 55 => .inl z
  | 56 => .inl (base (stride N) 2+1)
  | 57 => .inl (base (stride N) 3+COO.weights z)
  | 58 => .inl (base (stride N) 2+COO.columns m)
  | 59 => .inl (base (stride N) 2+COO.weights m)
  | j => prev j

def layoutArgs (G : Network V E) (C : I → Finset V) (o : Layered C J) (N T L M : ℕ)
    (u : V) (δ c : ℝ) : ℕ → Cell :=
  tableHeader (fairArgs G C N T L M δ c) (Fintype.card V) (Fintype.card E)
    (cells G.endpoints).length (ownerCells C u o).length (nz C) N

def solverData (G : Network V E) (u v : V) (ls : Cells) : ℕ → Cells
  | 0 => keys (terminals u v)
  | 1 => ls
  | 2 => G.indexed.cells
  | _ => []

def layoutData (G : Network V E) (C : I → Finset V) (o : Layered C J) (u v : V) :=
  solverData G u v (ownerCells C u o)

def layoutInput (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (N T L M : ℕ) (u v : V) (δ c : ℝ) :=
  encode (stride N) 3 (layoutArgs G C o N T L M u δ c) (layoutData G C o u v)

omit [DecidableEq V] in
theorem owner_length (C : I → Finset V) (u : V) (o : Layered C J) :
    (ownerCells C u o).length = (Fintype.card J+1)*(Fintype.card V+1) := by
  rw [ownerCells,Record.cells_length Indexed.Boundary.labels labels_length]
  rw [seedOwners_length]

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
  unfold layoutArgs tableHeader
  split <;> first | exact other |
    (try simp only [endpoint_length,nz,balance_size,COO.weights,COO.columns,base,stride])
  all_goals exact decide_eq_true (by omega)

theorem solverData_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (ls : List (Fin (Fintype.card V) → Option (Fin (Fintype.card (Option I)))))
    (u v : V) (i : ℕ) : Record.Valid w (solverData G u v (ls.flatMap Indexed.Boundary.labels) i) := by
  have := dim.vertices
  have := dim.edges
  have := dim.rows
  have := dim.entries
  have other := fairData_valid dim room u v
  unfold stride at room
  unfold solverData
  split
  · exact keys_valid _ (by omega)
  · exact labels_valid (by rw [Fintype.card_option]; omega) _
  · exact other 2 (by decide)
  simp [Record.Valid]

theorem layoutData_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (o : Layered C J) (u v : V) (i : ℕ) : Record.Valid w (layoutData G C o u v i) :=
  solverData_valid dim room (seedOwners o u) u v i

theorem layoutInput_fits (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (size : (ownerCells C u o).length < stride N) (T L M : ℕ) (v : V) (δ c : ℝ) :
    InputFits w (layoutInput G C o N T L M u v δ c) := by
  apply Workspace.fits room (by decide) (layoutArgs_valid dim room size _ _ _ _ _)
  exact fun i _ => layoutData_valid dim room o u v i

end GraphAlgorithms.Congestion.Network.Balance
