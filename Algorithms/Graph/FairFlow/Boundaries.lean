import Algorithms.Graph.FairFlow.Theory.BoundaryCost
import Algorithms.Graph.FairFlow.Theory.TestLevels
import Algorithms.Matrix.Indexed.BoundaryProgram

/-! Boundary capacities from a shared stream of endpoints and capacities.
In the compact instance the output is already in the order required
for the seed page of the fair solver. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.COO MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I L : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype L]
  (G : Network V E) {n N w b : ℕ} {S : Fin n → Finset V}

def endpoints : List (Boundary.Edge (Fintype.card V)) :=
  List.ofFn fun i : Fin (Fintype.card E) =>
    let e := (Fintype.equivFin E).symm i
    ⟨Fintype.equivFin V (G.src e),Fintype.equivFin V (G.dst e),G.cap e⟩

def owners (a : Layered S L) :=
  (univ : Finset L).toList.map (fun l => a.owner l ∘ (Fintype.equivFin V).symm)

theorem boundaries (a : Layered S L) :
    Boundary.output G.endpoints (owners a) = G.cut ∘ S := by
  classical
  funext i
  rw [Boundary.output_eq,endpoints,owners,Function.comp_apply,← G.cut_layers S a]
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  apply sum_congr rfl
  intro l _
  rw [List.map_ofFn,List.sum_ofFn,← (Fintype.equivFin E).sum_comp]
  simp

def BoundaryRun (a : Layered S L) (w b : ℕ) :=
  let xs := Boundary.input G.endpoints (owners a)
  let out := vectorEnc.encode (List.ofFn (G.cut ∘ S))
  InputFits w xs ∧
    ExecutesSlice w (Boundary.program.program 18) (.initList (.inl 0) xs) out
      (G.boundaryCost (Fintype.card L)) ∧
    G.boundaryCost (Fintype.card L) ≤ G.boundaryCost (b+3)

variable {G} [Fintype I] {C : I → Finset V}

theorem Dimensions.boundary_run (h : G.Dimensions C N) (wide : 8 ≤ w)
    (room : 16*N < 2^w) (a : Layered S L) (num : n ≤ Fintype.card I+1)
    (levels : Fintype.card L ≤ b+3) : G.BoundaryRun a (w+b+1) b := by
  have es : G.endpoints.length = Fintype.card E := by simp [endpoints]
  have ls : (owners a).length = Fintype.card L := by simp [owners]
  obtain ⟨size,fit⟩ := h.boundaryRoom room num levels
  have lim : Boundary.limit G.endpoints (owners a) < 2^(w+b+1) := by
    rwa [Boundary.limit_eq,es,ls]
  have r := Boundary.run (by omega) size lim
  rw [boundaries,es,ls] at r
  exact ⟨Boundary.fits size lim,r,Nat.add_le_add_left (Nat.mul_le_mul_right _ levels) _⟩

theorem Dimensions.seed_run (h : G.Dimensions C N) (wide : 8 ≤ w)
    (room : 16*N < 2^w) (a : Layered C L) (levels : Fintype.card L ≤ b+2) (s : V) :
    G.BoundaryRun (costLayers C s a) (w+b+1) b :=
  h.boundary_run wide room _ (by rw [Fintype.card_option]) (by rw [Fintype.card_option]; omega)

def numberedLayers (ps : List (V → V)) :=
  let f := (Fintype.equivFin (Fin ps.length × V)).symm
  (finalLayers ps).reindex f f.injective

end GraphAlgorithms.Congestion.Network
