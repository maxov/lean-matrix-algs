import Algorithms.Graph.FairFlow.Compress
import Algorithms.Graph.Incidence.Budget

/-! Compute the sampling parameter from raw input in the same program
that drops zero slots and stores the normalized graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

omit [Fintype V] in
theorem sum_pad (f : ↥(live G.cap) → ℝ) : ∑ i, G.pad f i = ∑ i, f i := by
  calc
    _ = ∑ i ∈ live G.cap, G.pad f i := by
      symm
      exact sum_subset (subset_univ _) (fun i _ hi => by simp [pad,hi])
    _ = _ := by rw [← sum_coe_sort]; exact sum_congr rfl (fun i _ => G.pad_at f i)

theorem indexed_bits : Edges.bits G.indexed = G.autoBits := by
  rw [Edges.bits,indexed_inUnits,COO.sum_flatten,sum_pad]
  rfl

variable [DecidableEq E]

def SetupRun :=
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E+G.autoBits)
  let xs := Edges.graphEnc.encode ⟨_,_,G.indexed⟩
  let ys := Edges.preparedEnc.encode (G.autoBits,Fintype.card V,G.unitCap,indices G.liveIndex,
    (G.normalized.indexedBy G.liveOrder).coords.triples)
  InputFits w xs ∧ ∃ j, ExecutesSlice w (Edges.prepareGraph.program 14) (.initList (.inl 0) xs) ys j ∧
    j ≤ 71*Fintype.card E+4*G.autoBits+99

theorem setup_run : G.SetupRun := by
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E+G.autoBits)
  obtain ⟨wide,room⟩ := space_of_width (le_refl w)
  have fit : COO.width (Fintype.card E)+1+4*(Fintype.card E+1)+Fintype.card V < 2^w := by
    unfold COO.width COO.height COO.weights COO.columns; omega
  have input := Edges.graph_fits G.indexed (by omega : Fintype.card V < 2^w) (by omega)
  have b : Edges.bits G.indexed < 2^w := by rw [indexed_bits]; omega
  have run := Edges.prepareGraph_time.executesSlice (a := ⟨_,_,G.indexed⟩)
    ⟨⟨⟨wide,input,rfl⟩,fit⟩,b⟩
    ((by decide : Edges.prepareGraph.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))
  simp only [Edges.preparedInput,G.live_reduced,G.indexed_bits] at run
  exact ⟨input,run⟩

end GraphAlgorithms.Congestion.Network
