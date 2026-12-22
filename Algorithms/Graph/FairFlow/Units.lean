import Algorithms.Graph.FairFlow.Theory.Normalize
import Algorithms.Graph.Incidence.Unit
import Algorithms.Graph.Congestion.Theory.Indexed

/-! The normalized graph in the original edge numbering. The weight
scan preserves isolated vertices, loops and zero slots. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.Order
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

theorem indexed_unit : G.indexed.unitWeight = G.unitCap := by
  let xs := List.ofFn G.indexed.weight
  let c := xs.foldl minNonzero 0
  have least : LeastNonzero xs c := leastNonzero_fold xs
  have mem (y : ℝ) : y ∈ xs ↔ ∃ e, G.cap e = y := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(Fintype.equivFin E).symm i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨Fintype.equivFin E i,COO.flatten_at G.cap i⟩
  have e : G.indexed.unitWeight = if c = 0 then 1 else c := rfl
  rw [e,unitCap]
  split
  next empty =>
    rw [dite_eq_right]
    rintro ⟨i,hi⟩
    exact (least.lower _ ((mem _).mpr ⟨i,rfl⟩) ((mem_live _ _).mp hi)).1 empty
  next nz =>
    obtain ⟨i,hi⟩ := (mem c).mp (least.member nz)
    have active : i ∈ live G.cap := (mem_live _ _).mpr (hi ▸ nz)
    have h : (live G.cap).Nonempty := ⟨i,active⟩
    rw [dite_eq_left h]
    refine le_antisymm (le_min' _ _ _ ?_) (min'_le _ _ (mem_image.mpr ⟨i,active,hi⟩))
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (least.lower _ ((mem _).mpr ⟨j,rfl⟩) ((mem_live _ _).mp hj)).2

theorem indexed_inUnits :
    G.indexed.inUnits.weight = COO.flatten (G.pad G.normalized.cap) := by
  funext j
  obtain ⟨i,rfl⟩ := (Fintype.equivFin E).surjective j
  change COO.flatten G.cap _ / G.indexed.unitWeight = _
  rw [indexed_unit,COO.flatten_at,COO.flatten_at,pad]
  split
  · rfl
  next no => simp [show G.cap i = 0 by simpa using no]

def UnitRun (G : Network V E) :=
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E)
  let xs := Edges.graphEnc.encode ⟨_,_,G.indexed⟩
  let ys := Edges.unitEnc.encode (⟨_,_,G.indexed.inUnits⟩,G.unitCap)
  InputFits w xs ∧ G.indexed.inUnits.weight = COO.flatten (G.pad G.normalized.cap) ∧
    ∃ j, ExecutesSlice w (Edges.normalizeWeights.program 0) (.initList (.inl 0) xs) ys j ∧
      j ≤ 21*Fintype.card E+28

theorem unit_run : G.UnitRun := by
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E)
  obtain ⟨wide,room⟩ := space_of_width (le_refl w)
  have fit : COO.width (Fintype.card E)+Fintype.card V < 2^w := by
    unfold COO.width COO.height COO.weights COO.columns; omega
  have input := Edges.graph_fits G.indexed (by omega : Fintype.card V < 2^w) (by omega)
  refine ⟨input,G.indexed_inUnits,?_⟩
  rw [← G.indexed_unit]
  exact Edges.normalize_time.executesSlice (a := ⟨_,_,G.indexed⟩) ⟨⟨wide,input,rfl⟩,fit⟩
    ((by decide : Edges.normalizeWeights.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

end GraphAlgorithms.Congestion.Network
