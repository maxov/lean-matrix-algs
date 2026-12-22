import Algorithms.Graph.FairFlow.BuildSeed

/-! Pass the computed tables directly to the fair solver. The forest template and terminal vector survive the whole preparation pass. -/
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

variable {c : ℝ}

/-- Only the occupied prefixes of the three pages matter. The remaining
cells may contain scratch data from an earlier invocation. -/
structure Resident (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (u v : V) (a : ℕ) (s : Machine) : Prop where
  endpoints : Packed a s 0 (keys (terminals u v))
  owners : Packed a s 1 (ownerCells C u o)
  graph : Packed a s 2 G.indexed.cells

omit [DecidableEq V] in
theorem solverData_loaded {h : ℕ} {ls : Cells} (dim : G.Dimensions C N) (size : ls.length < stride N)
    (stored : OutputsSlice s.mem 64 (pages (stride N) h (solverData G u v ls))) (count : 3 ≤ h) :
    Packed (stride N) s 0 (keys (terminals u v)) ∧ Packed (stride N) s 1 ls ∧
      Packed (stride N) s 2 G.indexed.cells := by
  have := dim.pos
  refine ⟨of_pages (i := 0) stored (by simp; omega) ?_,of_pages (i := 1) stored (by simp; omega) size,
    of_pages (i := 2) stored (by simp; omega) (graphFits dim)⟩
  change (keys (terminals u v)).length < stride N
  rw [keys,List.length_ofFn,stride]; omega

omit [DecidableEq V] in
theorem layoutLoaded {h : ℕ} (dim : G.Dimensions C N) (size : (ownerCells C u o).length < stride N)
    (stored : OutputsSlice s.mem 64 (pages (stride N) h (layoutData G C o u v)))
    (count : 3 ≤ h) :
    Resident G C o u v (stride N) s := by
  obtain ⟨ends,labels,edges⟩ := solverData_loaded dim size stored count
  exact ⟨ends,labels,edges⟩

omit [DecidableEq V] in
theorem Resident.tables (h : Resident G C o u v (stride N) s) (dim : G.Dimensions C N)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c)) :
    Tables G C o u (stride N) s := by
  have := dim.rows
  have := dim.vertices
  refine ⟨?_,?_,?_,⟨h.graph,⟨?_,?_,?_,?_⟩,?_⟩,h.owners,?_,?_,?_,?_,?_⟩
  all_goals try rw [regs]; rfl
  · rw [Fintype.card_option,stride]; omega
  · unfold stride; omega

theorem prepareForest (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (h : Resident G C o u v (stride N) s) (ne : u ≠ v)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c)) :
    ∃ t, ExecWithin w buildForest s t G.forestTime ∧ ForestScan.Raw G (stride N) t.mem ∧
      Stored (stride N) t 16 (COO.flatten (Network.pair u v 1)) ∧ Before (stride N) s t 9 ∧
      Tables G C o u (stride N) t := by
  have := dim.vertices
  have := dim.edges
  have constants : Constants V s := by constructor <;> rw [regs] <;> rfl
  obtain ⟨t,run,raw,term,e⟩ := buildForest_spec ready constants
    ⟨by unfold stride; omega,by unfold stride; omega,ready.fit⟩
    (h.tables dim regs).edges h.endpoints ne
  have data : Resident G C o u v (stride N) t :=
    ⟨e.packed h.endpoints (by decide),e.packed h.owners (by decide),e.packed h.graph (by decide)⟩
  exact ⟨t,run,raw,term,e,data.tables dim (e.regs.trans regs)⟩

omit [DecidableEq V] in
theorem keepForest (raw : ForestScan.Raw G a s.mem) (fr : PageRange a s t 0 9 17) :
    ForestScan.Raw G a t.mem :=
  raw.keep (fun j lo hi => fr.mem j lo (hi.trans_le (base_mono _ (by decide : (16 : Page) ≤ 17))))

theorem Built.from_pages (h : Built G C u (stride N) s t) (dim : G.Dimensions C N)
    (ready : Workspace.Ready w (stride N) s)
    (raw : ForestScan.Raw G (stride N) s.mem)
    (term : Stored (stride N) s 16 (COO.flatten (Network.pair u v 1)))
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (graph : Packed (stride N) s 2 G.indexed.cells)
    (seed : SparsePage (stride N) s 5 (seedTable C u)) :
    Instance G C T L M w (stride N) u v δ t ∧ get t 44 = .inr c := by
  refine instance_of_pages dim (ready.keep h.regs) ?_ (h.keep 2 (by decide) graph)
    h.tests h.capacities (seed.keep fun r => h.keep 5 (by decide) r) h.costs
    (h.stable.vector term (by decide) (by decide)) ?_
  · intro j ok
    rw [h.regs,regs,registers,registers]
    split_ifs <;> try rfl
    simp at ok
    unfold layoutArgs tableHeader
    split <;> first | rfl | omega
  exact keepForest raw h.stable

end GraphAlgorithms.Congestion.Network.Balance
