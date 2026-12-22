import Algorithms.Graph.FairFlow.RepairInput
import Algorithms.Graph.FairFlow.Start

/-! The full fair solver uses seventeen input pages. The seed matrix occupies the future demand page. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open RAMLib.Algebraic
variable {c : ℝ}

def fairHeader (prev : ℕ → Cell) (seeds M : ℕ) (δ c : ℝ) : ℕ → Cell
  | 43 => .inr (-1)
  | 44 => .inr c
  | 49 => .inr (-2)
  | 51 => .inr (2*δ)
  | 53 => .inr (1/4)
  | 54 => .inr (3/4)
  | 62 => .inr M
  | 63 => .inl seeds
  | j => prev j

def fairArgs (G : Network V E) (C : I → Finset V) (N T L M : ℕ) (δ c : ℝ) : ℕ → Cell :=
  fairHeader (repairArgs G C N T L 1) (Fintype.card (Option I)) M δ c

def fairData (G : Network V E) (C : I → Finset V) (N : ℕ) (u v : V) : ℕ → Cells
  | 5 => triples (seedTable C u)
  | 0 => fields (G.seedCosts C u)
  | 16 => fields (COO.flatten (Network.pair u v 1))
  | i => repairData G C N 0 i

def fairInput (G : Network V E) (C : I → Finset V) (N T L M : ℕ) (u v : V) (δ c : ℝ) :=
  encode (stride N) 17 (fairArgs G C N T L M δ c) (fairData G C N u v)

omit [DecidableEq V] in
theorem fairArgs_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (T L M : ℕ) (δ c : ℝ) :
    ∀ j, 34 ≤ j → j < 64 → admissible w (fairArgs G C N T L M δ c j) = true := by
  intro j lo hi
  unfold fairArgs fairHeader
  split <;> try rfl
  · have := dim.rows
    change decide (Fintype.card (Option I) < 2^w) = true
    rw [Fintype.card_option]
    unfold stride at room
    exact decide_eq_true (by omega)
  exact repairArgs_valid dim room T L 1 j lo hi

theorem fairData_valid (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (u v : V) : ∀ i < 17, Record.Valid w (fairData G C N u v i) := by
  intro i hi
  have := dim.vertices
  have := dim.edges
  have := dim.rows
  have := dim.entries
  unfold stride at room
  unfold fairData
  split
  · exact triples_valid (seedTable C u) (by rw [Fintype.card_option]; omega)
      (by omega) (by rw [seed_size]; omega)
  · exact fields_valid _
  · exact fields_valid _
  rw [repairData]
  split
  next lt => exact data_valid dim room 0 _ lt
  exact ForestScan.page_valid ⟨by omega,by omega,room⟩ _

theorem fairInput_fits (dim : G.Dimensions C N) (room : 64+32*stride N < 2^w)
    (T L M : ℕ) (u v : V) (δ c : ℝ) : InputFits w (fairInput G C N T L M u v δ c) := by
  apply Workspace.fits room (by decide) (fairArgs_valid dim room _ _ _ _ _)
  exact fairData_valid dim room u v

/-- Only payloads used by the solver need to be present. A preceding
preparation pass can use the other pages and parameter registers. -/
theorem instance_of_pages (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : ∀ j : Slot, j.val ∉ [47,48,50,55,56,57,58,59] →
      get s j = registers (stride N) (fairArgs G C N T L M δ c) j)
    (graph : Packed (stride N) s 2 G.indexed.cells)
    (tests : SparsePage (stride N) s 3 (G.balanceTable C))
    (cap : Stored (stride N) s 4 (COO.flatten G.cap))
    (seed : SparsePage (stride N) s 5 (seedTable C u))
    (costs : Stored (stride N) s 0 (G.seedCosts C u))
    (term : Stored (stride N) s 16 (COO.flatten (Network.pair u v 1)))
    (raw : ForestScan.Raw G (stride N) s.mem) :
    Instance G C T L M w (stride N) u v δ s ∧ get s 44 = .inr c := by
  have game : Inputs G C T w (stride N) s := by
    refine game_of_pages dim ready ?_ graph tests cap
    intro j lo hi
    rw [regs _ (by simp; omega),registers]
    split_ifs <;> try omega
    unfold fairArgs fairHeader
    split <;> try omega
    unfold repairArgs repairHeader
    split <;> first | rfl | omega
  refine ⟨⟨game,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,seed,costs,term,raw,?_,?_⟩,?_⟩
  all_goals rw [regs _ (by decide)]; rfl

omit [DecidableEq V] in
theorem seedFits (dim : G.Dimensions C N) (u : V) : (triples (seedTable C u)).length < stride N := by
  have := dim.entries
  have := dim.pos
  rw [triples_size,seed_size,COO.height,COO.weights,COO.columns,stride]
  omega

theorem loaded_tables (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : ∀ j : Slot, j.val ∉ [47,48,50,55,56,57,58,59] →
      get s j = registers (stride N) (fairArgs G C N T L M δ c) j)
    (stored : ∀ i : Page, i.val ∈ [0,2,3,4,5,16] → (fairData G C N u v i.val).length < stride N →
      Packed (stride N) s i (fairData G C N u v i.val))
    (raw : ForestScan.Raw G (stride N) s.mem) :
    Instance G C T L M w (stride N) u v δ s ∧ get s 44 = .inr c := by
  have := dim.vertices
  have := dim.rows
  refine instance_of_pages dim ready regs (stored 2 (by decide) (graphFits dim))
    (.ofPacked (stored 3 (by decide) ((triples_size _).trans_lt (testsFit dim))))
    (stored_fields (stored 4 (by decide) (capFits dim)))
    (.ofPacked (stored 5 (by decide) (seedFits dim u)))
    (stored_fields (stored 0 (by decide) ?_)) (stored_fields (stored 16 (by decide) ?_)) raw
  · change (fields (G.seedCosts C u)).length < stride N
    rw [fields,List.length_ofFn,Fintype.card_option,stride]; omega
  change (fields (COO.flatten (Network.pair u v 1))).length < stride N
  rw [fields,List.length_ofFn,stride]; omega

theorem fairLoaded (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (regs : get s = registers (stride N) (fairArgs G C N T L M δ c))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 17 (fairData G C N u v))) :
    Instance G C T L M w (stride N) u v δ s ∧ get s 44 = .inr c := by
  have := dim.vertices
  have := dim.edges
  have raw := ForestScan.raw_loaded (G := G) (a := stride N) (w := w)
    ⟨by unfold stride; omega,by unfold stride; omega,ready.fit⟩
    (pages_prefix stored (by decide : 16 ≤ 17)) (by
      intro j lo hi
      unfold fairData
      split <;> try omega
      rw [repairData,ite_eq_right (by omega)])
  exact loaded_tables dim ready (fun j _ => congrFun regs j)
    (fun _ hi size => of_pages stored (by simp at hi; omega) size) raw

end GraphAlgorithms.Congestion.Network.Balance
