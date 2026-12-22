import Algorithms.Graph.FairFlow.PassInput
import Algorithms.Graph.FairFlow.Repair

/-! Add the correction schedule and oriented edges to the game input. Page six is reserved for the accumulator. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {L : ℕ} {c κ : ℝ}

open RAMLib.Algebraic

def repairHeader (prev : ℕ → Cell) (n arcs N L : ℕ) (κ : ℝ) : ℕ → Cell
  | 41 => .inr (1/2)
  | 42 => .inr 2
  | 56 => .inr κ⁻¹
  | 45 => .inl (base (stride N) 14+arcs)
  | 46 => .inl (base (stride N) 10+n)
  | 60 => .inr κ
  | 61 => .inr L
  | j => prev j

def repairArgs (G : Network V E) (C : I → Finset V) (N T L : ℕ) (κ : ℝ) : ℕ → Cell :=
  repairHeader (args G C T) (Fintype.card V) (ForestScan.arcs G (stride N)).length N L κ

def repairData (G : Network V E) (C : I → Finset V) (N : ℕ) (d : V → ℝ) (i : ℕ) :=
  if i < 6 then data G C d i else ForestScan.page G (stride N) i

def repairInput (G : Network V E) (C : I → Finset V) (N T L : ℕ) (κ : ℝ) (d : V → ℝ) :=
  encode (stride N) 16 (repairArgs G C N T L κ) (repairData G C N d)

omit [DecidableEq V] in
theorem repairArgs_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w) (T L : ℕ) (κ : ℝ) :
    ∀ j, 34 ≤ j → j < 64 → admissible w (repairArgs G C N T L κ j) = true := by
  intro j lo hi
  unfold repairArgs repairHeader
  split
  · rfl
  · rfl
  · rfl
  · rw [ForestScan.arcs_length]
    have := dim.edges
    change decide (64+14*stride N+14*Fintype.card E < 2^w) = true
    unfold stride at *
    exact decide_eq_true (by omega)
  · have := dim.vertices
    change decide (64+10*stride N+Fintype.card V < 2^w) = true
    unfold stride at *
    exact decide_eq_true (by omega)
  · rfl
  · rfl
  exact args_valid dim room T j lo hi

theorem repairInput_fits (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (T L : ℕ) (κ : ℝ) (d : V → ℝ) : InputFits w (repairInput G C N T L κ d) := by
  apply Workspace.fits room (by decide) (repairArgs_valid dim room _ _ _)
  intro i hi
  rw [repairData]
  split
  next lt => exact data_valid dim room d _ lt
  have := dim.edges
  have := dim.vertices
  exact ForestScan.page_valid ⟨by unfold stride; omega,by unfold stride; omega,room⟩ _

theorem repairLoaded (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (repairArgs G C N T L κ))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 16 (repairData G C N d))) :
    Inputs G C T w (stride N) s ∧ Stored (stride N) s 5 (COO.flatten d) ∧
      Factors G (stride N) L κ s ∧ get s 56 = .inr κ⁻¹ := by
  have game : Inputs G C T w (stride N) s ∧ Stored (stride N) s 5 (COO.flatten d) := by
    apply loaded_from dim ready
    · intro i lo hi
      rw [regs,registers]
      split_ifs <;> try omega
      unfold repairArgs repairHeader
      split <;> first | rfl | omega
    intro i lt size
    have eq : data G C d i.val = repairData G C N d i.val := by simp [repairData,lt]
    rw [eq] at size ⊢
    exact of_pages stored (by omega) size
  have := dim.edges
  have := dim.vertices
  have raw := ForestScan.raw_loaded (G := G) (a := stride N) (w := w)
    ⟨by unfold stride; omega,by unfold stride; omega,ready.fit⟩ stored
    (fun j lo _ => by rw [repairData,ite_eq_right (by omega)])
  refine ⟨game.1,game.2,⟨?_,?_,?_,?_,raw,?_,?_⟩,?_⟩
  all_goals rw [regs]; rfl

end GraphAlgorithms.Congestion.Network.Balance
