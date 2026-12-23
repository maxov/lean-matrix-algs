import Applications.Cut.Uniform.Fixed.Reference
import Applications.Cut.Uniform.Fixed.Link

/-! Single-program uniform sparsest cut on the exact algebraic RAM.
The instruction list is fixed before either dimension, the network,
its capacities or any random bits are supplied. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms RAMLib Work
open RAMLib.Parameters (Linked Word time width)
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Online.Source}
variable {n m k : ℕ}

def execute (code : Flat.Program r) (wide : 2^1 < 2^w) (t : ℕ) (G : GraphAlgorithms.Graph n m) :=
  Online.run (step (signSource w wide) code) t (0,Program.start r G.network.rawCells)

def Correct (code : Flat.Program r) (w t : ℕ) (G : GraphAlgorithms.Graph n m) :=
  ∃ wide : 2^1 < 2^w,
    code.length ≤ 2^w ∧ InputFits w G.network.rawCells ∧
    Workspace (signSource w wide) code (0,Program.start r G.network.rawCells) t (t+9) ∧
    Cslib.OracleComp.QueriesSatisfy (· = 1) (execute code wide t G) ∧
    (execute code wide t G).expectReal (fun a => a.result.elim 1
      (fun y => Random.miss (Answer G w y))) ≤ ((n:ℝ)^3)⁻¹

theorem Program.correct (P : Program r) (compiled : P.Compiled k)
    (G : GraphAlgorithms.Graph n m) (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (large : ∀ d : Dimensions, d.n = n → d.m = m →
      width n k ≤ w ∧ P.code.size < 2^w ∧ Space d w) :
    Correct P.list w (clock k n m) G := by
  let conn := (connected_iff G edges pos).mpr connected
  obtain ⟨t,F,cert,call⟩ := preprocessAt_spec G hn edges pos conn density
  let H := roundedNetwork G.src G.dst cert
  have input : H.Input (hierarchyDepth n) := by
    simpa only [List.length_finRange] using rounded_input (graph G edges) (by simpa using hn) cert
  have le : H.autoBits ≤ Family.largest n := hierarchy_autoBits_le hn input
  let d : Dimensions := ⟨n,m,H.autoBits,hn,density,le⟩
  obtain ⟨wide,fit,space⟩ := large d rfl rfl
  have room : savedEnd (offset n) n m < 2^w := space.saved
  have base : Family.base n m ≤ offset n := base_le d
  have init := RAMLib.Algebraic.exec_word (s := initial G.network.rawCells) (dst := 21)
    (by unfold savedEnd at room; omega : offset n < 2^w)
  obtain ⟨a,prep,data,_⟩ := call (s := (initial G.network.rawCells).set 21 (.inl (offset n)))
    rfl rfl (initial_slice _) ((le_max_left ..).trans base) room
  have total := Family.time_le hn density input
  have first := sampling (wide := space.wide) le space total (init.within.seq prep) data
  have bound := P.link d G (s := signSource w space.wide) fit space compiled wide first
    (fun z good => ⟨good.2,solving edges pos conn le space total data z good.1⟩)
  have valid := Edges.graph_fits G.network.indexed
    (by rw [Fintype.card_fin]; unfold savedEnd at room; omega : Fintype.card (Fin n) < 2^w)
    (by rw [Fintype.card_fin]; unfold savedEnd at room; omega)
  refine ⟨space.wide,?_,valid,workspace ..,allowed (step (signSource w space.wide) P.list)
    (clock k n m) (0,Program.start r G.network.rawCells),?_⟩
  · simpa [Program.list,Flat.Block.program] using Nat.succ_le_of_lt fit
  unfold Program.trial at bound
  rw [Trial.check_zero] at bound
  exact bound

/-- One instruction list suffices for the full density-bounded class,
including multigraphs. The constants also precede both dimensions. -/
theorem verified : ∃ (r : ℕ) (code : Flat.Program r) (D k : ℕ),
    ∀ {n m : ℕ} (G : GraphAlgorithms.Graph n m), 2 ≤ n →
      (∀ e, G.src e ≠ G.dst e) → (∀ e, 0 < G.weight e) →
      (∀ S, Cut.Valid S → 0 < Cut.capacity G S) → m ≤ n^2 →
      clock k n m + 9 ≤ (n+m)*bits n^(2*k+2599) ∧
      Correct code (D*bits n) (clock k n m) G := by
  obtain ⟨r,k,P,compiled⟩ := Program.exists_compiled
  obtain ⟨D,fit⟩ := resources P k
  refine ⟨r,P.list,D,k,fun G hn edges pos connected density =>
    ⟨clock_bound _ _ _ hn,P.correct compiled G hn edges pos connected density ?_⟩⟩
  intro d eq _
  rw [← eq]
  exact fit d

/-- The graph hypotheses alone imply the required edge bound. -/
theorem verified_simple : ∃ (r : ℕ) (code : Flat.Program r) (D k : ℕ),
    ∀ {n m : ℕ} (G : GraphAlgorithms.Graph n m), 2 ≤ n →
      (∀ e, G.src e ≠ G.dst e) → G.NoParallelEdges → (∀ e, 0 < G.weight e) →
      (∀ S, Cut.Valid S → 0 < Cut.capacity G S) →
      clock k n m + 9 ≤ (n+m)*bits n^(2*k+2599) ∧
      Correct code (D*bits n) (clock k n m) G := by
  obtain ⟨r,code,D,k,h⟩ := verified
  exact ⟨r,code,D,k,fun G hn edges distinct pos conn =>
    h G hn edges pos conn ((distinct.edge_count_le edges).trans (Nat.choose_le_pow _ _))⟩

end UniformCut.RAM.Fixed
