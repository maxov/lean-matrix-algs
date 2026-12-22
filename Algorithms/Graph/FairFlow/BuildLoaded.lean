import Algorithms.Graph.FairFlow.BuildInput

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

omit [DecidableEq V] in
theorem layoutLoaded (dim : G.Dimensions C N) (size : (ownerCells C u o).length < stride N)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 9 (layoutData G C o u v))) :
    Tables G C o u (stride N) s := by
  have := dim.edges
  have := dim.entries
  have := dim.rows
  have := dim.vertices
  have fit : COO.height (nz C) < stride N := by
    rw [nz,balance_size,COO.height,COO.weights,COO.columns,stride]
    omega
  refine ⟨of_pages (i := 3) stored (by decide) ((triples_size (unscaled C)).trans_lt fit),
    stored_fields (of_pages (i := 0) stored (by decide) ?_),
    ⟨of_pages (i := 2) stored (by decide) ?_,⟨?_,?_,?_,?_⟩,?_⟩,
    of_pages (i := 7) stored (by decide) size,of_pages (i := 8) stored (by decide) ?_,
    ?_,?_,?_,?_,?_⟩
  all_goals try rw [regs]; rfl
  · change (fields (0 : Vec (Fintype.card (Option I)+1))).length < stride N
    rw [fields,List.length_ofFn,Fintype.card_option,stride]; omega
  · change G.indexed.cells.length < stride N
    rw [Graph.cells_length,stride]; omega
  · unfold stride; omega
  · change (keys (costIndex C)).length < stride N
    rw [keys,List.length_ofFn,balance_size,stride]; omega

theorem prepareForest (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (h : Tables G C o u (stride N) s) (ne : u ≠ v)
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 9 (layoutData G C o u v))) :
    ∃ t, ExecWithin w buildForest s t G.forestTime ∧ ForestScan.Raw G (stride N) t.mem ∧
      Stored (stride N) t 16 (COO.flatten (Network.pair u v 1)) ∧ get t = get s ∧
      OutputsSlice t.mem 64 (pages (stride N) 9 (layoutData G C o u v)) := by
  have := dim.vertices
  have := dim.edges
  have constants : Constants V s := by constructor <;> rw [regs] <;> rfl
  have idx : Packed (stride N) s 6 (keys (terminals u v)) :=
    of_pages (i := 6) stored (by decide) (by
      change (keys (terminals u v)).length < stride N
      rw [keys,List.length_ofFn,stride]; omega)
  obtain ⟨t,run,raw,term,e⟩ := buildForest_spec ready constants
    ⟨by unfold stride; omega,by unfold stride; omega,ready.fit⟩ h.edges idx ne
  refine ⟨t,run,raw,term,e.regs,RAMLib.Algebraic.Record.keepSlice stored ?_⟩
  intro j _ hi
  rw [pages,List.length_ofFn] at hi
  exact e.mem _ hi

theorem Built.instance (h : Built G C u (stride N) s t) (dim : G.Dimensions C N)
    (ready : Workspace.Ready w (stride N) s)
    (raw : ForestScan.Raw G (stride N) s.mem)
    (term : Stored (stride N) s 16 (COO.flatten (Network.pair u v 1)))
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 9 (layoutData G C o u v))) :
    Instance G C T L M w (stride N) u v δ t ∧ get t 44 = .inr c := by
  have := dim.vertices
  have := dim.edges
  apply loaded_tables dim (ready.keep h.regs)
  · intro j ok
    rw [h.regs,regs,registers,registers]
    split_ifs <;> try rfl
    simp at ok
    unfold layoutArgs
    split <;> first | rfl | omega
  · intro i used fit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    have cases : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 16 := by
      simp only [Fin.ext_iff]; exact used
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.costs.fields
    · apply h.keep 2 (by decide)
      exact of_pages (data := layoutData G C o u v) (i := 2) stored (by decide) fit
    · exact h.tests
    · exact h.capacities.fields
    · apply h.keep 5 (by decide)
      exact of_pages (data := layoutData G C o u v) (i := 5) stored (by decide) fit
    exact (h.stable.vector term (by decide) (by decide)).fields
  exact raw.keep (fun j lo hi => h.stable.mem j lo (by
    change j < 64+16*stride N at hi
    change j < 64+17*stride N
    omega))

end GraphAlgorithms.Congestion.Network.Balance
