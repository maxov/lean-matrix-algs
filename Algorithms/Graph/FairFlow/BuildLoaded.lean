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
  obtain ⟨π,signed,cost⟩ := signedCells_eq o u
  refine ⟨⟨π,?_,?_⟩,
    stored_fields (of_pages (i := 0) stored (by decide) ?_),
    ⟨of_pages (i := 2) stored (by decide) (graphFits dim),⟨?_,?_,?_,?_⟩,?_⟩,
    of_pages (i := 7) stored (by decide) size,
    ?_,?_,?_,?_,?_⟩
  all_goals try rw [regs]; rfl
  · rw [← signed]
    apply of_pages (i := 3) stored (by decide)
    change (signedCells o u).length < _
    rw [signed]
    exact (triples_size _).trans_lt (testsFit dim)
  · rw [← cost]
    apply of_pages (i := 8) stored (by decide)
    change (costCells o u).length < _
    rw [cost,keys,List.length_ofFn,nz,balance_size,stride]; omega
  · change (fields (0 : Vec (Fintype.card (Option I)+1))).length < stride N
    rw [fields,List.length_ofFn,Fintype.card_option,stride]; omega
  · unfold stride; omega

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
    unfold layoutArgs
    split <;> first | rfl | omega
  exact raw.keep (fun j lo hi => h.stable.mem j lo (by
    change j < 64+16*stride N at hi
    change j < 64+17*stride N
    omega))

theorem Built.instance (h : Built G C u (stride N) s t) (dim : G.Dimensions C N)
    (ready : Workspace.Ready w (stride N) s)
    (raw : ForestScan.Raw G (stride N) s.mem)
    (term : Stored (stride N) s 16 (COO.flatten (Network.pair u v 1)))
    (regs : get s = registers (stride N) (layoutArgs G C o N T L M u δ c))
    (stored : OutputsSlice s.mem 64 (pages (stride N) 9 (layoutData G C o u v))) :
    Instance G C T L M w (stride N) u v δ t ∧ get t 44 = .inr c := by
  refine h.from_pages dim ready raw term regs (of_pages (i := 2) stored (by decide) (graphFits dim))
    (seed_page o u (of_pages (i := 5) stored (by decide) ?_))
  change (seedCells o u).length < _
  obtain ⟨π,eq⟩ := seedCells_eq o u
  rw [eq,triples_size,← triples_size (seedTable C u)]
  exact seedFits dim u

end GraphAlgorithms.Congestion.Network.Balance
