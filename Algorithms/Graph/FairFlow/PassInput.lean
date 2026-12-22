import Algorithms.Matrix.Workspace.Return
import Algorithms.Graph.FairFlow.Pass

/-! Encoding for one residual game. The edge and test arrays remain resident across the prescribed rounds. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

open RAMLib.Algebraic

def stride (N : ℕ) := 8*N+4

def args (_G : Network V E) (_C : I → Finset V) (T : ℕ) : ℕ → Cell
  | 34 => .inl (Fintype.card V)
  | 35 => .inl (Fintype.card E)
  | 36 => .inl (rows I)
  | 37 => .inr 0
  | 38 => .inr 1
  | 39 => .inr (rate T)
  | 40 => .inr (steps I T)
  | _ => .inl 0

def data (G : Network V E) (C : I → Finset V) (d : V → ℝ) : ℕ → Cells
  | 2 => G.indexed.cells
  | 3 => triples (G.balanceTable C)
  | 4 => fields (COO.flatten G.cap)
  | 5 => fields (COO.flatten d)
  | _ => []

def input (G : Network V E) (C : I → Finset V) (T N : ℕ) (d : V → ℝ) :=
  encode (stride N) 6 (args G C T) (data G C d)

omit [DecidableEq V] in
theorem args_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w) (T : ℕ) :
    ∀ j, 34 ≤ j → j < 64 → admissible w (args G C T j) = true := by
  obtain ⟨n,m,k,_,_⟩ := dim
  intro j _ _
  unfold stride at room
  unfold args
  split <;> simp [admissible,rows] <;> omega

theorem data_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w) (d : V → ℝ) :
    ∀ i < 6, Record.Valid w (data G C d i) := by
  obtain ⟨n,m,k,z,_⟩ := dim
  unfold stride at room
  intro i hi
  interval_cases i
  · simp [data,Record.Valid]
  · simp [data,Record.Valid]
  · exact triples_valid G.indexed.coords (by omega) (by omega) (by omega)
  · exact triples_valid (G.balanceTable C) (by simp; omega) (by omega)
      (by rw [balance_size]; omega)
  · exact fields_valid (COO.flatten G.cap)
  · exact fields_valid (COO.flatten d)

theorem input_fits (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w) (T : ℕ) (d : V → ℝ) :
    InputFits w (input G C T N d) := by
  exact Workspace.fits room (by decide) (args_valid dim room _) (data_valid dim room _)

theorem triples_size {m n z : ℕ} (A : COO m n z) : (triples A).length = COO.height z :=
  COO.triples_length _

theorem loaded_game (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : ∀ i : Slot, 34 ≤ i.val → i.val ≤ 40 → get s i = args G C T i.val)
    (stored : ∀ i : Page, 2 ≤ i.val → i.val < 5 → (data G C d i.val).length < stride N →
      Packed (stride N) s i (data G C d i.val)) :
    Inputs G C T w (stride N) s := by
  obtain ⟨n,m,k,z,_⟩ := dim
  have size (i : Page) (lo : 2 ≤ i.val) (lt : i.val < 5) : Packed (stride N) s i (data G C d i.val) := by
    apply stored i lo lt
    generalize eq : i.val = j at lo lt ⊢
    interval_cases j <;> simp only [data,stride]
    all_goals first | rw [Graph.cells_length] | rw [triples_size] | rw [fields,List.length_ofFn]
    all_goals first | omega |
      (simp only [COO.height,COO.weights,COO.columns,balance_size]; omega)
  exact ⟨ready,regs _ (by decide) (by decide),regs _ (by decide) (by decide),regs _ (by decide) (by decide),regs _ (by decide) (by decide),
    regs _ (by decide) (by decide),regs _ (by decide) (by decide),regs _ (by decide) (by decide),
    size 2 (by decide) (by decide),size 3 (by decide) (by decide),
    stored_fields (size 4 (by decide) (by decide)),by unfold stride; omega,by simp [rows,stride]; omega⟩

theorem loaded_from (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : ∀ i : Slot, 34 ≤ i.val → i.val ≤ 40 → get s i = args G C T i.val)
    (stored : ∀ i : Page, i.val < 6 → (data G C d i.val).length < stride N →
      Packed (stride N) s i (data G C d i.val)) :
    Inputs G C T w (stride N) s ∧ Stored (stride N) s 5 (COO.flatten d) := by
  refine ⟨loaded_game (d := d) dim ready regs (fun j _ lt => stored j (by omega)),?_⟩
  apply stored_fields
  apply stored 5 (by decide)
  have := dim.vertices
  change (fields (COO.flatten d)).length < stride N
  rw [fields,List.length_ofFn,stride]
  omega

theorem loaded (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (args G C T))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 6 (data G C d))) :
    Inputs G C T w (stride N) s ∧ Stored (stride N) s 5 (COO.flatten d) := by
  apply loaded_from dim ready _ (fun _ lt => of_pages stored lt)
  intro i lo hi
  rw [regs,registers]
  split_ifs <;> first | rfl | omega

end GraphAlgorithms.Congestion.Network.Balance
